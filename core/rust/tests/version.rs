//! One tag releases every part, so every part names one version: the crate, the Lake
//! package, the changelog's newest line and each tag the README shows. A release bumps
//! them together, and this test fails when one is left behind.

use std::path::Path;

/// The crate's version, which the other files must name.
const VERSION: &str = env!("CARGO_PKG_VERSION");

fn read(file: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    std::fs::read_to_string(root.join(file)).unwrap()
}

/// The text between `before` and `after` on the first line that holds `before`.
fn first_between<'a>(text: &'a str, before: &str, after: &str) -> Option<&'a str> {
    let rest = text.lines().find_map(|line| line.split_once(before))?.1;
    Some(rest.split_once(after)?.0)
}

/// The release tag slots in `README.md` (`Current version:`, public `core/v` tag, Go `@v`,
/// Cargo `tag = "core/v`, Lake `@ "core/v`), without the leading `v`. Prose mentions of
/// other versions (such as upstream rule sets) are not checked here.
fn readme_tags(text: &str) -> [Option<&str>; 5] {
    [
        first_between(text, "Current version: `v", "`"),
        first_between(text, "(tag `core/v", "`"),
        first_between(text, "(`@v", "`"),
        first_between(text, "tag = \"core/v", "\""),
        first_between(text, "@ \"core/v", "\""),
    ]
}

/// One line per file that names another version than `version`, or none where one is due.
fn problems(version: &str, lakefile: &str, changelog: &str, readme: &str) -> Vec<String> {
    let mut problems = Vec::new();
    let mut check = |file: &str, found: Option<&str>| match found {
        Some(v) if v == version => {}
        Some(v) => problems.push(format!("{file} names {v}, the crate {version}")),
        None => problems.push(format!("{file} names no version")),
    };
    check(
        "lean/lakefile.lean",
        first_between(lakefile, "version := v!\"", "\""),
    );
    check("CHANGELOG.md", first_between(changelog, "- `v", "`"));
    for found in readme_tags(readme) {
        check("README.md", found);
    }
    problems
}

#[test]
fn every_part_names_the_crate_version() {
    let found = problems(
        VERSION,
        &read("lean/lakefile.lean"),
        &read("CHANGELOG.md"),
        &read("README.md"),
    );
    assert!(found.is_empty(), "{found:#?}");
}

/// The check sees a string left behind: each file in turn with an older version, and the
/// crate bumped alone.
#[test]
fn a_version_left_behind_fails() {
    let (lakefile, changelog, readme) = (
        read("lean/lakefile.lean"),
        read("CHANGELOG.md"),
        read("README.md"),
    );
    let old = "0.0.1";
    let stale = |text: &str| text.replace(VERSION, old);
    let cases = [
        (
            stale(&lakefile),
            changelog.clone(),
            readme.clone(),
            "lean/lakefile.lean",
        ),
        (
            lakefile.clone(),
            stale(&changelog),
            readme.clone(),
            "CHANGELOG.md",
        ),
        (
            lakefile.clone(),
            changelog.clone(),
            stale(&readme),
            "README.md",
        ),
    ];
    for (lakefile, changelog, readme, file) in cases {
        let found = problems(VERSION, &lakefile, &changelog, &readme);
        assert!(!found.is_empty(), "{file} with {old} passed");
        assert!(
            found
                .iter()
                .all(|p| p.starts_with(&format!("{file} names {old}"))),
            "{found:#?}"
        );
    }
    let found = problems("99.0.0", &lakefile, &changelog, &readme);
    assert!(found.len() >= 3, "{found:#?}");
    let found = problems(VERSION, "package x where\n", &changelog, &readme);
    assert_eq!(found, ["lean/lakefile.lean names no version"]);
    // Mentioning an unrelated vX.Y.Z in README prose does not fail the release-tag check.
    let with_prose = format!("{readme}\nRules come from upstream v8.30.1.\n");
    assert!(
        problems(VERSION, &lakefile, &changelog, &with_prose).is_empty(),
        "prose version should not fail"
    );
}
