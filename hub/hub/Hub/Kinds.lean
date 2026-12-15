import Hub.Ocsf

/-!
The kinds' fixed words: what the read side
serves of each, its code, headline, why it matters, what to do and the console's one action.
-/

namespace Hub

structure Kind where
  code : String
  headline : String
  why : String
  todo : String
  /-- A member's kind's one action; a health item's words name none. -/
  action : Option String := none
deriving Inhabited

def overBudgetStep : String :=
  "Open the alert rules page and label this rule's findings; if most are not real, the rule needs tuning."

def kinds : Array Kind := #[
  { code := "pkg.installed"
    headline := "Malicious package installed"
    why := "Its install step may already have run malware on this machine."
    todo := "Open the evidence, then remove the package and investigate what it ran."
    action := some "open" },
  { code := "pkg.blocked"
    headline := "Malicious package install stopped"
    why := "Something asked for malware: a typo, a bad dependency or an attacker."
    todo := "Open the evidence to find what asked for it; accept once that is fixed."
    action := some "open" },
  { code := "pkg.unpinned"
    headline := "Risky package installed without a version"
    why := "Without a fixed version the install can pick a malicious one."
    todo := "Open the evidence and pin a safe version, then accept."
    action := some "open" },
  { code := "pkg.lockfile"
    headline := "Project pins a malicious package"
    why := "Installing that project's dependencies would run the malware."
    todo := "Open the evidence; replace the package before you install the project's dependencies, then accept."
    action := some "open" },
  { code := "pkg.exploited"
    headline := "Project uses a package attackers exploit"
    why := "Software with a flaw under active attack can be taken over."
    todo := "Open the evidence and upgrade the package to a fixed version."
    action := some "open" },
  { code := "pkg.vulnerable"
    headline := "Project uses a package with a known flaw"
    why := "A known flaw can let an attacker in."
    todo := "Open the evidence and upgrade the package when you can."
    action := some "open" },
  { code := "pkg.other"
    headline := "Package guard flagged a package"
    why := "A bad package runs code with your rights when it is installed or used."
    todo := "Open the evidence; accept it if you did this, otherwise investigate."
    action := some "open" },
  { code := "persist.access"
    headline := "Login or admin access changed"
    why := "Attackers add themselves a way back in or a way to become admin."
    todo := "Accept it if you made the change; otherwise investigate."
    action := some "accept" },
  { code := "persist.preload"
    headline := "Code set to load into every program"
    why := "Code loaded this way runs inside everything, which rootkits use."
    todo := "Accept it if you made the change; otherwise investigate."
    action := some "accept" },
  { code := "persist.agent-hook-removed"
    headline := "Hook removed from AI agent settings"
    why := "The removed hook may be the guard that checks the agent's commands."
    todo := "Accept it if you removed it; otherwise put the hook back."
    action := some "accept" },
  { code := "persist.agent-hook"
    headline := "AI agent settings now run a program"
    why := "A planted hook runs each time the agent starts, a known way to take it over."
    todo := "Accept it if you made the change; otherwise investigate."
    action := some "accept" },
  { code := "persist.tool-setting"
    headline := "Tool setting now runs a program"
    why := "Such a setting runs code each time you use the tool."
    todo := "Accept it if you made the change; otherwise investigate."
    action := some "accept" },
  { code := "persist.editor-task"
    headline := "Project now runs a task in the editor"
    why := "A planted task can run code as soon as you open the project in the editor."
    todo := "Accept it if you added the task; otherwise remove it before you open the project."
    action := some "accept" },
  { code := "persist.python-startup"
    headline := "Code set to run each time Python starts"
    why := "Malicious packages plant such files to run inside every Python program."
    todo := "Accept it if a package you installed added it; otherwise investigate."
    action := some "accept" },
  { code := "persist.autostart"
    headline := "Program set to start on its own"
    why := "Malware does this to keep running after a restart."
    todo := "Accept it if you or an install you ran made the change; otherwise investigate."
    action := some "accept" },
  { code := "persist.blind"
    headline := "Startup-file watcher cannot name who changes files"
    why := "Until it can, a change to a startup file cannot be traced to a program."
    todo := "Check that the network and process monitor runs, then accept."
    action := some "accept" },
  { code := "persist.other"
    headline := "Startup file changed"
    why := "Malware changes such files to keep running after a restart."
    todo := "Accept it if you made the change; otherwise investigate."
    action := some "accept" },
  { code := "secret.git"
    headline := "Secret in a repository's history"
    why := "Anyone with a copy of the repository can read it, even after it was deleted."
    todo := "Revoke the secret and make a new one; allow it only if it is no risk, such as a test key."
    action := some "allow" },
  { code := "secret.file"
    headline := "Secret in a file"
    why := "Any program that reads the file can use it."
    todo := "Move it into the secrets file or revoke it; allow it only if it is no risk, such as a test key."
    action := some "allow" },
  { code := "secret.other"
    headline := "Secret scanner found a problem"
    why := "An exposed secret lets someone else act as you."
    todo := "Fix the file, or allow it if it is safe."
    action := some "allow" },
  { code := "sniff.download-run"
    headline := "Program ran a downloaded script"
    why := "Scripts fetched and run in one step are a common way malware gets in."
    todo := "Open the evidence; resolve it if you ran it, otherwise investigate."
    action := some "open" },
  { code := "sniff.reverse-shell"
    headline := "Remote-controlled shell opened"
    why := "This is how an attacker takes remote control."
    todo := "Open the evidence now; disconnect this machine from the network if you did not do this."
    action := some "open" },
  { code := "sniff.webshell"
    headline := "Web shell signs"
    why := "Attackers use web shells to run commands through a server."
    todo := "Open the evidence; resolve it if you did this, otherwise investigate."
    action := some "open" },
  { code := "sniff.temp-run"
    headline := "Program ran from a temporary folder"
    why := "Malware often runs from temporary folders, which every program can write to."
    todo := "Open the evidence; resolve it if a build or tool of yours did this, otherwise investigate."
    action := some "open" },
  { code := "sniff.mining"
    headline := "Crypto mining signs"
    why := "A hidden miner uses this machine for someone else's profit."
    todo := "Open the evidence; resolve it if you did this, otherwise investigate."
    action := some "open" },
  { code := "sniff.callback"
    headline := "Contact with a remote-control server"
    why := "Malware calls such servers for orders or to send data out."
    todo := "Open the evidence to find the program; if it is not yours, disconnect and investigate."
    action := some "open" },
  { code := "sniff.rootkit"
    headline := "Rootkit signs"
    why := "A rootkit hides an attacker inside the system itself."
    todo := "Open the evidence now; disconnect this machine from the network if you did not do this."
    action := some "open" },
  { code := "sniff.cover-tracks"
    headline := "Logs deleted or protection turned off"
    why := "Attackers erase their traces and switch off defences."
    todo := "Open the evidence; resolve it if you did this, otherwise investigate."
    action := some "open" },
  { code := "sniff.recon"
    headline := "Search for passwords or system details"
    why := "This is what an attacker does right after getting in."
    todo := "Open the evidence; resolve it if you did this, otherwise investigate."
    action := some "open" },
  { code := "sniff.shell"
    headline := "Shell started in an unusual way"
    why := "Attackers use ordinary tools to start a shell that checks miss."
    todo := "Open the evidence; resolve it if you did this, otherwise investigate."
    action := some "open" },
  { code := "sniff.intel"
    headline := "Contact with a known malicious server"
    why := "Malware contacts such servers for orders or to send data out."
    todo := "Open the evidence to find the program; if it is not yours, disconnect and investigate."
    action := some "open" },
  { code := "sniff.baseline"
    headline := "Unusual activity for this laptop"
    why := "New behaviour is either a tool you just started using or something that got in."
    todo := "Mark it a false positive if it is yours; otherwise investigate."
    action := some "fp" },
  { code := "sniff.judge"
    headline := "Model flagged suspicious activity"
    why := "It looked like steps an attacker takes."
    todo := "Look at what happened; investigate if it was not you."
    action := none },
  { code := "sniff.other"
    headline := "Suspicious program activity"
    why := "It matched a pattern attackers use."
    todo := "Open the evidence; resolve it if you did this, otherwise investigate."
    action := some "open" },
  { code := "other"
    headline := "Serious finding"
    why := "A sensor ranks it high enough to need you."
    todo := "Look at what happened; investigate if it was not you."
    action := none }
]

def Kind.byCode? (code : String) : Option Kind :=
  kinds.find? (·.code == code)

/-! ## From a module's words to a kind's code: the sensors' titles are their contract -/

private def before (text : String) (sep : String) : Option String :=
  match text.splitOn sep with
  | head :: _ :: _ => some head
  | _ => none

private def hasText (text word : String) : Bool :=
  (text.splitOn word).length > 1

def secretKind (title : String) : Option String :=
  if title.startsWith "Secret in git history of " then some "secret.git"
  else if title.startsWith "Secret in " then some "secret.file"
  else none

def pkgKind (title : String) : Option String := do
  let head ← before title ":"
  match head with
  | "Known-malicious package in a lockfile" => some "pkg.lockfile"
  | "Known-exploited vulnerability" => some "pkg.exploited"
  | "Vulnerable package" => some "pkg.vulnerable"
  | "Install of a package with malicious versions, none pinned" => some "pkg.unpinned"
  | _ =>
    if head.startsWith "Known-malicious " || head.startsWith "Known malicious " then
      if head.endsWith " package blocked" then some "pkg.blocked"
      else if hasText head " package installed" then some "pkg.installed"
      else none
    else none

def persistKind (title : String) : Option String := do
  if title == "Sniffer unreachable: writers that exited are unknown" then
    return "persist.blind"
  let head ← before title ":"
  let verb ← before head " "
  let label := (head.drop (verb.length + 1)).toString
  if !(verb == "New" || verb == "Changed" || verb == "Removed") then none
  match label with
  | "SSH authorized key" | "SSH file" | "sudoers rule" | "account" | "PAM file"
  | "polkit rule" => some "persist.access"
  | "preloaded library" | "dynamic linker file" => some "persist.preload"
  | "agent setting that runs a program" =>
    some (if verb == "Removed" then "persist.agent-hook-removed" else "persist.agent-hook")
  | "git setting that runs a program" | "package manager setting" => some "persist.tool-setting"
  | "editor task" => some "persist.editor-task"
  | "Python start-up file" => some "persist.python-startup"
  | "systemd unit" | "systemd generator" | "cron job" | "at job" | "shell startup file"
  | "autostart entry" | "udev rule" | "init script" | "motd script" | "package manager hook"
  | "kernel module setting" | "D-Bus service or policy" | "NetworkManager dispatcher script"
  | "GRUB setting" => some "persist.autostart"
  | _ => none

/-- In order: the first whose word the rule's name holds. -/
private def snifferRules : Array (String × Array String) := #[
  ("sniff.download-run", #["download and execute", "curl/wget", "piped to"]),
  ("sniff.reverse-shell", #["reverse shell"]),
  ("sniff.webshell", #["webshell", "web shell"]),
  ("sniff.mining", #["crypto mining", "mining pool", "cryptocoin", "monero"]),
  ("sniff.callback", #["callback", "beaconing", "cobalt strike", "tunneling", "ngrok",
    "localtonet", "external service interaction", "killswitch", "telegram", "txt answer"]),
  ("sniff.rootkit", #["rootkit"]),
  ("sniff.cover-tracks", #["clearing", "audit rules deleted", "history file deletion",
    "stopped via", "mask system", "disabling security", "ufw disable"]),
  ("sniff.recon", #["recon", "credential", "passwd", "shadow", "sensitive file", "discovery",
    "hacktool"]),
  ("sniff.temp-run", #["tmp directory", "tmp folder", "shared memory"]),
  ("sniff.shell", #["shell", "gtfobin", "nohup", "one-liner", "java children", "omigod"])
]

/-- `to_lowercase` as far as the words above can tell: the only non-ASCII letters that lower to
ASCII are the Kelvin sign and the dotted capital I. -/
private def lower (text : String) : String :=
  String.ofList <| text.toList.flatMap fun c =>
    if c.toNat == 0x212A then ['k']
    else if c.toNat == 0x0130 then ['i', Char.ofNat 0x307]
    else [c.toLower]

def snifferKind (typeId : Option Int) (rule : String) : Option String :=
  if typeId == some Ocsf.analyticIntel then some "sniff.intel"
  else if typeId == some Ocsf.analyticBaseline then some "sniff.baseline"
  else if typeId == some Ocsf.analyticJudge then some "sniff.judge"
  else
    let rule := lower rule
    (snifferRules.find? fun r => r.2.any (hasText rule ·)).map (·.1)

#guard pkgKind "Known malicious npm package installed: x" == some "pkg.installed"
  && pkgKind "Known-malicious npm package blocked: x" == some "pkg.blocked"
  && pkgKind "Vulnerable package: x" == some "pkg.vulnerable"
  && (pkgKind "No colon").isNone
#guard persistKind "New editor task: app/.vscode/tasks.json, by code" == some "persist.editor-task"
  && persistKind "Removed agent setting that runs a program: x" == some "persist.agent-hook-removed"
  && (persistKind "Moved cron job: x").isNone
#guard snifferKind none "Possible Reverse Shell" == some "sniff.reverse-shell"
  && snifferKind (some 9) "x" == some "sniff.intel"
  && (snifferKind none "nothing here").isNone

end Hub
