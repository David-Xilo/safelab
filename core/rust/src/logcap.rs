//! The test helper for the contract's log rule (`contract/README.md`, "Logs"): a module's
//! tests call it on the log its own rotation left. Each check returns `None` when the log
//! keeps the rule. Its messages hold counts and file suffixes, never a path or a line,
//! since a log holds captured data.

use std::collections::HashSet;
use std::fs::File;
use std::io::{self, BufRead, BufReader};
use std::path::{Path, PathBuf};

/// `attention.schema.json`'s `log_cap_bytes`: the most bytes the file a module appends to
/// may hold. A module may set a lower cap, never a higher one.
pub const CAP_BYTES: u64 = 64 << 20;
/// `attention.schema.json`'s `log_keep_files`: rotated files kept beside a log.
pub const KEEP_FILES: usize = 4;

/// `path`'s `n`th rotated file; 0 is the live file.
fn rotated(path: &Path, n: usize) -> PathBuf {
    if n == 0 {
        return path.to_owned();
    }
    let mut name = path.as_os_str().to_owned();
    name.push(format!(".{n}"));
    PathBuf::from(name)
}

/// Fails a log over its cap: the live file or any rotated file `.1`..`.KEEP_FILES` holding
/// more than `cap_bytes`, or any rotated file past [`KEEP_FILES`] (`.5`, `.6`, ...). No log
/// yet passes. `cap_bytes` is the module's own cap, so a test can rotate at a small size; one
/// over [`CAP_BYTES`] fails.
pub fn check(path: &Path, cap_bytes: u64) -> Option<String> {
    if cap_bytes == 0 || cap_bytes > CAP_BYTES {
        return Some(format!(
            "log: the cap of {cap_bytes} bytes is not within 1 and {CAP_BYTES}"
        ));
    }
    for n in 0..=KEEP_FILES {
        match std::fs::metadata(rotated(path, n)) {
            Ok(m) if m.len() > cap_bytes => {
                return Some(if n == 0 {
                    format!("log: {} bytes, over its cap of {cap_bytes}", m.len())
                } else {
                    format!(
                        "log: file .{n} is {} bytes, over its cap of {cap_bytes}",
                        m.len()
                    )
                });
            }
            Err(e) if e.kind() != io::ErrorKind::NotFound => {
                return Some(if n == 0 {
                    "log: the live file cannot be read".to_owned()
                } else {
                    format!("log: file .{n} cannot be read")
                });
            }
            _ => {}
        }
    }
    if let Some(base) = path.file_name().and_then(|s| s.to_str()) {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let prefix = format!("{base}.");
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let Some(name) = name.to_str() else { continue };
                let Some(suffix) = name.strip_prefix(&prefix) else {
                    continue;
                };
                if !suffix.is_empty()
                    && suffix.bytes().all(|b| b.is_ascii_digit())
                    && let Ok(k) = suffix.parse::<usize>()
                    && k > KEEP_FILES
                {
                    return Some(format!(
                        "log: a file .{k}, past the {KEEP_FILES} rotated files kept"
                    ));
                }
            }
        }
    }
    None
}

/// Checks the log after a compaction: [`check`] holds, every file ends on a whole line, and
/// each line of `kept`, as written and without its newline, is in the live file or a
/// rotated one. `kept` is what the module must not lose: the lines of its open and
/// suppressed findings, or nothing for a log with no such set (an audit log).
pub fn check_compaction(path: &Path, cap_bytes: u64, kept: &[&[u8]]) -> Option<String> {
    if let Some(problem) = check(path, cap_bytes) {
        return Some(problem);
    }
    let mut missing: HashSet<&[u8]> = kept.iter().copied().collect();
    let total = missing.len();
    for n in 0..=KEEP_FILES {
        if let Some(problem) = scan(&rotated(path, n), n, &mut missing) {
            return Some(problem);
        }
    }
    (!missing.is_empty()).then(|| format!("log: {} of {total} kept lines are gone", missing.len()))
}

/// Strikes each whole line of one file from `missing` and fails a file cut in a line.
fn scan(path: &Path, n: usize, missing: &mut HashSet<&[u8]>) -> Option<String> {
    let file = match File::open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return None,
        Err(_) => return Some(format!("log: file {n} cannot be read")),
    };
    let mut reader = BufReader::new(file);
    let mut line = Vec::new();
    loop {
        line.clear();
        match reader.read_until(b'\n', &mut line) {
            Ok(0) => return None,
            Ok(_) => {}
            Err(_) => return Some(format!("log: file {n} cannot be read")),
        }
        if line.pop() != Some(b'\n') {
            return Some(format!("log: file {n} ends inside a line"));
        }
        missing.remove(line.as_slice());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> Self {
            let dir = std::env::temp_dir().join(format!("logcap-{name}-{}", uuid::Uuid::now_v7()));
            std::fs::create_dir(&dir).unwrap();
            Self(dir)
        }

        fn log(&self) -> PathBuf {
            self.0.join("events.jsonl")
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn want(problem: Option<String>, word: &str) {
        assert!(
            problem.as_deref().is_some_and(|p| p.contains(word)),
            "got {problem:?}, want {word:?}"
        );
    }

    #[test]
    fn check_enforces_size_and_rotation_caps() {
        let dir = TempDir::new("cap");
        let log = dir.log();
        assert_eq!(check(&log, 10), None, "no log yet");
        assert_eq!(check(&log, CAP_BYTES), None);
        want(check(&log, CAP_BYTES + 1), "not within");
        want(check(&log, 0), "not within");

        std::fs::write(&log, "123456789\n").unwrap();
        assert_eq!(check(&log, 10), None, "a log at its cap");
        std::fs::write(&log, "1234567890\n").unwrap();
        want(check(&log, 10), "over its cap");

        std::fs::write(&log, "").unwrap();
        std::fs::write(rotated(&log, KEEP_FILES), "{}\n").unwrap();
        assert_eq!(check(&log, 10), None, "the last rotated file kept");
        std::fs::write(rotated(&log, 2), "1234567890\n").unwrap();
        want(check(&log, 10), "over its cap");
        std::fs::remove_file(rotated(&log, 2)).unwrap();
        std::fs::write(rotated(&log, KEEP_FILES + 2), "{}\n").unwrap();
        want(check(&log, 10), "past the 4 rotated files");
        std::fs::remove_file(rotated(&log, KEEP_FILES + 2)).unwrap();
        std::fs::write(rotated(&log, KEEP_FILES + 1), "{}\n").unwrap();
        want(check(&log, 10), "past the 4 rotated files");
    }

    #[test]
    fn check_compaction_finds_a_lost_line_a_cut_one_and_leaks_no_data() {
        let kept: [&[u8]; 2] = [br#"{"uid":"open"}"#, br#"{"uid":"suppressed"}"#];
        let open = "{\"uid\":\"open\"}\n";
        let suppressed = "{\"uid\":\"suppressed\"}\n";
        let cases: [(String, &str, Option<&str>); 6] = [
            (
                suppressed.to_owned(),
                "{\"uid\":\"open\"}\n{\"uid\":\"old\"}\n",
                None,
            ),
            (
                suppressed.to_owned(),
                "{\"uid\":\"old\"}\n",
                Some("1 of 2 kept lines"),
            ),
            (
                format!("{{\"uid\": \"suppressed\"}}\n{open}"),
                "",
                Some("1 of 2 kept lines"),
            ),
            (
                format!("{{\"a\":{{\"uid\":\"open\"}}}}\n{suppressed}"),
                "",
                Some("1 of 2 kept lines"),
            ),
            (
                format!("{open}{{\"uid\":\"suppressed\"}}"),
                "",
                Some("ends inside a line"),
            ),
            (
                format!("{}{suppressed}", open.repeat(100)),
                "",
                Some("over its cap"),
            ),
        ];
        for (live, oldest, expected) in cases {
            let dir = TempDir::new("compaction");
            let log = dir.log();
            std::fs::write(&log, &live).unwrap();
            if !oldest.is_empty() {
                std::fs::write(rotated(&log, KEEP_FILES), oldest).unwrap();
            }
            let got = check_compaction(&log, 1000, &kept);
            match expected {
                None => assert_eq!(got, None, "{live}"),
                Some(word) => want(got, word),
            }
        }
        let dir = TempDir::new("private-folder");
        let log = dir.log();
        assert_eq!(check_compaction(&log, 1000, &[]), None, "no kept set");
        std::fs::write(&log, "{\"uid\":\"payload\"}\n").unwrap();
        let problem = check_compaction(&log, 1000, &[br#"{"uid":"captured"}"#]).unwrap();
        for leak in ["private-folder", "payload", "captured"] {
            assert!(!problem.contains(leak), "{problem}");
        }
    }
}
