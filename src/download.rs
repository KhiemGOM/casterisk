//! Libraries from git (docs/libraries_plan.md, L3b): gives the folder with the files of one commit. It downloads them once, with the `git`
//! program, and after that it needs no internet and no `git`.
//!
//! In the folder of the user, `libraries/HASH` has the files of the commit, and `libraries/HASH.from` has a sum of them and the addresses that
//! gave them. The download goes to a folder of its own first, so a stop halfway leaves nothing that looks complete.

use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// A command of git that failed says this much at most.
const LONGEST: usize = 300;
/// The folder for a question about the newest commit starts with this, and not with a hash.
const NEWEST: &str = "newest";
/// A folder of a download that is so many seconds old belongs to a `cstar` that was stopped.
const OLD: u64 = 24 * 60 * 60;
/// A server that says nothing for so many seconds is given up. `CSTAR_GIT_WAIT` is another number, for a slow one.
const WAIT: u64 = 60;

/// What is wrong with the address of a repository, if something is. The address is not in the text: it could have a password in it.
/// `far` is true for a line in a library from git.
pub fn wrong_address(address: &str, far: bool) -> Option<String> {
    let forms = "the address of a repository starts with `https://` or `ssh://`, or with `file://` for one on this computer".to_string();
    // The short form of ssh, as GitHub shows it. Another name than `git` is not repeated, it could be a secret.
    if let Some((server, path)) = address.strip_prefix("git@").and_then(|rest| rest.split_once(':')).filter(|(server, _)| !server.contains('/') && !address.contains(|c: char| c.is_control() || c.is_whitespace())) {
        return Some(format!("{forms}: write this one as `ssh://git@{server}/{}`", path.trim_start_matches('/')));
    }
    let Some((kind @ ("https" | "ssh" | "file"), rest)) = address.split_once("://") else { return Some(forms) };
    if address.contains(|c: char| c.is_control() || c.is_whitespace()) {
        return Some("the address of a repository has no spaces in it".to_string());
    }
    if kind == "file" {
        // It would read repositories of the computer where it is used.
        return if far { Some("a library from git cannot use a `file://` address".to_string()) } else { None };
    }
    let (server, path) = rest.split_once('/').unwrap_or((rest, ""));
    let (user, host) = server.rsplit_once('@').map_or((None, server), |(user, host)| (Some(user), host));
    if user.is_some_and(|user| kind == "https" || user.contains(':')) {
        return Some(format!("the address has a name or a password in it, and everybody who gets the `{}` could read it: `git` asks its own settings for them", crate::project::MANIFEST));
    }
    // `ssh` would read a `-` in front as an order.
    let odd = |part: &str| part.is_empty() || part.starts_with('-');
    (odd(host) || user.is_some_and(odd) || path.is_empty()).then_some(forms)
}

/// The first digits of a hash, for a message.
pub fn short(commit: &str) -> &str {
    commit.get(..8).unwrap_or(commit)
}

/// The folder with the files of this commit. The error is one line of text.
pub fn folder(name: &str, address: &str, commit: &str) -> Result<PathBuf, String> {
    let root = root()?;
    let (kept, note) = (root.join(commit), root.join(format!("{commit}.from")));
    let known = kept.is_dir();
    if known {
        // The files are compared each time, so an edit in this folder never gets into a program.
        let text = std::fs::read_to_string(&note).unwrap_or_default();
        let mut lines = text.lines();
        if lines.next() != Some(sum(&kept)?.as_str()) {
            return Err(format!("the files of `{name}` are not the ones of the commit any more: delete the folder {}, and they are downloaded again", kept.display()));
        }
        if lines.any(|line| line == address) {
            return Ok(kept);
        }
    }
    // Also when the commit is there from another address: a wrong address would work here only.
    eprintln!("downloading {name}");
    let work = Work::new(&root, commit)?;
    let files = work.get(address, commit)?;
    let sum = sum(&files)?;
    // The note first: a folder without one counts as changed.
    let before = if known { std::fs::read_to_string(&note).unwrap_or_default() } else { String::new() };
    let others: String = before.lines().skip(1).filter(|line| *line != address).map(|line| format!("{line}\n")).collect();
    let cannot = |error: std::io::Error| format!("cannot write {}: {error}", kept.display());
    let new = work.folder.join("from");
    std::fs::write(&new, format!("{sum}\n{others}{address}\n")).map_err(cannot)?;
    put(&new, &note, false).map_err(cannot)?;
    if !known {
        put(&files, &kept, true).map_err(cannot)?;
    }
    Ok(kept)
}

/// The hash of the newest commit of a repository. The error is one line of text.
pub fn newest(address: &str) -> Result<String, String> {
    let work = Work::new(&root()?, NEWEST)?;
    let shown = work.git(true, &["ls-remote", "--", address, "HEAD"]).map_err(|said| format!("cannot read {address}: {said}"))?;
    let hash = shown.split_whitespace().next().unwrap_or("");
    if is_hash(hash) { Ok(hash.to_string()) } else { Err(format!("there is no commit in {address}")) }
}

/// A whole hash of a commit, as git writes it.
pub fn is_hash(text: &str) -> bool {
    text.len() == 40 && text.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f'))
}

/// The folder of the user for downloads. Not the temp folder, where others may write.
fn root() -> Result<PathBuf, String> {
    let from = |name: &str| std::env::var_os(name).filter(|path| !path.is_empty()).map(PathBuf::from);
    let folder = from("CSTAR_CACHE")
        .or_else(|| if cfg!(windows) { from("LOCALAPPDATA") } else { from("XDG_CACHE_HOME").or_else(|| Some(from("HOME")?.join(".cache"))) }.map(|folder| folder.join("cstar")))
        .ok_or("there is no folder for downloads: set CSTAR_CACHE to one")?;
    std::path::absolute(&folder).map(|folder| folder.join("libraries")).map_err(|error| format!("cannot use the folder {}: {error}", folder.display()))
}

/// Gives a file or a folder its last name. With `first`, another `cstar` that was faster is fine.
fn put(from: &Path, to: &Path, first: bool) -> std::io::Result<()> {
    let mut left = 40;
    loop {
        match std::fs::rename(from, to) {
            Ok(()) => return Ok(()),
            Err(_) if first && to.is_dir() => return Ok(()),
            Err(error) if left == 0 => return Err(error),
            // Windows says no for a moment while another program looks at a new file.
            Err(_) => std::thread::sleep(std::time::Duration::from_millis(50)),
        }
        left -= 1;
    }
}

/// The folder of one download. It is gone at the end, also after an error.
struct Work {
    folder: PathBuf,
}

impl Drop for Work {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.folder);
        // Goes only when it is empty.
        let _ = self.folder.parent().map(std::fs::remove_dir);
    }
}

/// Takes the folders of stopped downloads away. A new one can be in use, so it stays.
fn remove_old(root: &Path) {
    for entry in std::fs::read_dir(root).into_iter().flatten().flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let ours = name.split_once(".tmp").is_some_and(|(what, number)| (is_hash(what) || what == NEWEST) && number.parse::<u32>().is_ok());
        let old = || entry.metadata().and_then(|data| data.modified()).is_ok_and(|time| time.elapsed().is_ok_and(|age| age.as_secs() > OLD));
        if ours && old() {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

impl Work {
    fn new(root: &Path, name: &str) -> Result<Work, String> {
        let work = Work { folder: root.join(format!("{name}.tmp{}", std::process::id())) };
        // What a stopped run with the same number has left, and what others left long ago.
        let _ = std::fs::remove_dir_all(&work.folder);
        remove_old(root);
        // Once more: another `cstar` may take the empty folder around it away at the same moment.
        std::fs::create_dir_all(work.files()).or_else(|_| std::fs::create_dir_all(work.files())).map_err(|error| format!("cannot write {}: {error}", work.folder.display()))?;
        // An empty template: the one of the user may have hooks in it.
        work.git(true, &["init", "--quiet", "--template="])?;
        Ok(work)
    }

    fn files(&self) -> PathBuf {
        self.folder.join("files")
    }

    /// Downloads the commit and writes its files.
    fn get(&self, address: &str, commit: &str) -> Result<PathBuf, String> {
        let from = |said: String| format!("cannot get the commit {commit} from {address}: {said}");
        let fetch = ["fetch", "--progress", "--no-tags", "--no-recurse-submodules", "--no-write-fetch-head"];
        if let Err(said) = self.git(true, &[&fetch[..], &["--depth", "1", "--", address, commit]].concat()) {
            // An older server gives only whole branches and tags.
            if !said.contains("unadvertised object") {
                return Err(from(said));
            }
            self.git(true, &[&fetch[..], &["--", address, "+refs/heads/*:refs/all/heads/*", "+refs/tags/*:refs/all/tags/*"]].concat()).map_err(from)?;
        }
        if self.git(false, &["cat-file", "-t", commit]).map_err(|_| from("it is not there".to_string()))?.trim() != "commit" {
            return Err(format!("{commit} is not the hash of a commit in {address}; for a tag, `git rev-parse TAG^{{commit}}` shows the one of its commit"));
        }
        let names = self.git(false, &["ls-tree", "-r", "-z", "--name-only", commit]).map_err(from)?;
        if let Some((one, other)) = same_but_case(&names) {
            return Err(format!("the library has `{one}` and `{other}`, and some systems cannot keep both"));
        }
        // Each file as it is in the commit, for all systems and all settings.
        let info = self.folder.join("git").join("info");
        std::fs::create_dir_all(&info).and_then(|()| std::fs::write(info.join("attributes"), "* -text -eol -filter -ident -working-tree-encoding\n")).map_err(|error| format!("cannot write {}: {error}", info.display()))?;
        self.git(false, &["read-tree", commit]).map_err(from)?;
        self.git(false, &["checkout-index", "--all", "--index", "--quiet"]).map_err(from)?;
        if !self.git(false, &["ls-files", "--modified", "--deleted"]).map_err(from)?.trim().is_empty() {
            return Err(from("its files cannot be written on this system".to_string()));
        }
        Ok(self.files())
    }

    /// Runs git in the folder of the download. The settings of the user (a proxy, a password) count for the network only. An error is what git
    /// said, on one line.
    fn git(&self, network: bool, words: &[&str]) -> Result<String, String> {
        let nothing = if cfg!(windows) { "NUL" } else { "/dev/null" };
        let mut git = Command::new("git");
        // Inside a hook, git sets names such as GIT_DIR, and the download would go into the repository of the user.
        let ours = ["GIT_SSH", "GIT_SSH_COMMAND", "GIT_SSH_VARIANT", "GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM", "GIT_CONFIG_NOSYSTEM", "GIT_EXEC_PATH"];
        for (name, _) in std::env::vars_os() {
            let text = name.to_string_lossy().to_uppercase();
            if text.starts_with("GIT_") && !ours.contains(&text.as_str()) && !text.starts_with("GIT_SSL_") && !text.starts_with("GIT_PROXY_") {
                git.env_remove(&name);
            }
        }
        // No questions: nobody may be there to answer.
        git.env("GIT_TERMINAL_PROMPT", "0").env("GIT_ASKPASS", "").env("SSH_ASKPASS", "cstar-does-not-ask").env("SSH_ASKPASS_REQUIRE", "force").env("GCM_INTERACTIVE", "never");
        git.env("LC_ALL", "C").env("GIT_NO_REPLACE_OBJECTS", "1").env("GIT_ATTR_NOSYSTEM", "1");
        if !network {
            git.env("GIT_CONFIG_GLOBAL", nothing).env("GIT_CONFIG_NOSYSTEM", "1").env_remove("GIT_CONFIG_SYSTEM");
        }
        git.arg("--git-dir").arg(self.folder.join("git")).arg("--work-tree").arg(self.files());
        let hooks = format!("core.hooksPath={nothing}");
        let settings = [
            hooks.as_str(),
            "core.symlinks=false",
            "core.autocrlf=false",
            "core.longpaths=true",
            "core.protectNTFS=true",
            "core.protectHFS=true",
            "core.fsmonitor=false",
            "gc.auto=0",
            // What comes goes into one file at once, so `size` sees that a download moves.
            "fetch.unpackLimit=1",
            "transfer.unpackLimit=1",
            "maintenance.auto=false",
            "protocol.allow=never",
            "protocol.https.allow=always",
            "protocol.ssh.allow=always",
            "protocol.file.allow=always",
            "http.lowSpeedLimit=100",
            "http.lowSpeedTime=60",
        ];
        for setting in settings {
            git.args(["-c", setting]);
        }
        let done = output(git.args(words).current_dir(self.files()), network.then(|| self.folder.join("git")))?;
        if done.status.success() { Ok(String::from_utf8_lossy(&done.stdout).into_owned()) } else { Err(said(&String::from_utf8_lossy(&done.stderr))) }
    }
}

/// Runs git to its end. With a folder for what comes from the network, it is stopped when it says nothing for a while and nothing comes.
fn output(git: &mut Command, network: Option<PathBuf>) -> Result<Output, String> {
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(git, 0);
    let mut child = git.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|error| match error.kind() {
        std::io::ErrorKind::NotFound => "a library from git needs the program `git`, and it is not installed".to_string(),
        _ => format!("cannot start `git`: {error}"),
    })?;
    let wait = std::env::var("CSTAR_GIT_WAIT").ok().and_then(|text| text.parse().ok()).filter(|wait| *wait > 0).unwrap_or(WAIT);
    let (send, parts) = mpsc::channel();
    read(child.stdout.take(), true, send.clone());
    read(child.stderr.take(), false, send);
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let (mut last, mut before) = (Instant::now(), 0);
    loop {
        // It ends when both are closed.
        match parts.recv_timeout(Duration::from_secs(1)) {
            Ok((is_out, part)) => {
                last = Instant::now();
                if is_out { &mut stdout } else { &mut stderr }.extend(part);
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
            Err(mpsc::RecvTimeoutError::Timeout) => {
                let Some(folder) = &network else { continue };
                // One big file comes without a word.
                let now = size(folder);
                if now != before {
                    (last, before) = (Instant::now(), now);
                }
                if last.elapsed() < Duration::from_secs(wait) {
                    continue;
                }
                stop(&mut child);
                return Err(format!("the server said nothing for {wait} seconds; for a slow one, set CSTAR_GIT_WAIT to more seconds"));
            }
        }
    }
    let status = child.wait().map_err(|error| format!("cannot wait for `git`: {error}"))?;
    Ok(Output { status, stdout, stderr })
}

/// How many bytes are in the files of a folder. A file that goes away meanwhile counts as nothing.
fn size(folder: &Path) -> u64 {
    let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
    // Asked by the path: Windows does not keep the size in the folder up to date while a program writes.
    entries.map(|entry| if entry.file_type().is_ok_and(|kind| kind.is_dir()) { size(&entry.path()) } else { std::fs::metadata(entry.path()).map_or(0, |data| data.len()) }).sum()
}

/// Sends each part as it comes.
fn read(from: Option<impl std::io::Read + Send + 'static>, is_out: bool, to: mpsc::Sender<(bool, Vec<u8>)>) {
    let Some(mut from) = from else { return };
    std::thread::spawn(move || {
        let mut part = [0; 8192];
        while let Ok(count @ 1..) = from.read(&mut part) {
            if to.send((is_out, part[..count].to_vec())).is_err() {
                break;
            }
        }
    });
}

/// Stops git and the programs that it has started, such as `ssh`.
fn stop(child: &mut Child) {
    let number = child.id();
    let mut all = if cfg!(windows) { Command::new("taskkill") } else { Command::new("kill") };
    if cfg!(windows) {
        all.args(["/T", "/F", "/PID", &number.to_string()]);
    } else {
        all.args(["-KILL", "--", &format!("-{number}")]);
    }
    let _ = all.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status();
    let _ = child.kill();
    let _ = child.wait();
}

/// Is this a line that only shows how far a download is?
fn is_progress(line: &str) -> bool {
    line.contains(" objects: ") || line.contains(" deltas: ") || line.starts_with("remote: Total ")
}

/// What git said about an error, on one line: all up to its first `fatal:`, without warnings.
fn said(text: &str) -> String {
    let mut parts: Vec<String> = Vec::new();
    for line in text.split(['\n', '\r']).filter(|line| !is_progress(line)).map(|line| line.chars().filter(|c| !c.is_control()).collect::<String>()) {
        let line = line.trim();
        if line.is_empty() || line.starts_with("warning:") || line.starts_with("hint:") {
            continue;
        }
        parts.push(line.trim_start_matches("fatal: ").trim_start_matches("error: ").to_string());
        if line.starts_with("fatal:") {
            break;
        }
    }
    if parts.is_empty() {
        return "git failed and did not say why".to_string();
    }
    let whole = parts.join("; ");
    if whole.chars().count() > LONGEST { format!("{}...", whole.chars().take(LONGEST).collect::<String>()) } else { whole }
}

/// Two names in a list (with a zero after each) that differ only in small and capital letters. A folder counts too.
fn same_but_case(names: &str) -> Option<(String, String)> {
    let mut seen: std::collections::HashMap<String, &str> = std::collections::HashMap::new();
    for name in names.split('\0').filter(|name| !name.is_empty()) {
        for end in name.match_indices('/').map(|(at, _)| at).chain([name.len()]) {
            let other = seen.entry(name[..end].to_lowercase()).or_insert(&name[..end]);
            if *other != &name[..end] {
                return Some((other.to_string(), name[..end].to_string()));
            }
        }
    }
    None
}

/// A sum of all files in a folder: their names and what is in them. It finds an edit by accident, it is no wall against an attack: who can
/// write in this folder can write the note too.
fn sum(folder: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    collect(folder, "", &mut files).map_err(|error| format!("cannot read the folder {}: {error}", folder.display()))?;
    files.sort();
    let mut parts: Vec<Vec<u8>> = Vec::new();
    for (name, text) in files {
        parts.push(format!("{name}\0{}\0", text.len()).into_bytes());
        parts.push(text);
    }
    let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
    Ok(crate::runtime::sum(&parts))
}

fn collect(folder: &Path, front: &str, files: &mut Vec<(String, Vec<u8>)>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(folder)? {
        let entry = entry?;
        let name = format!("{front}{}", entry.file_name().to_string_lossy());
        let kind = entry.file_type()?;
        if kind.is_dir() {
            collect(&entry.path(), &format!("{name}/"), files)?;
        } else if kind.is_file() {
            files.push((name, std::fs::read(entry.path())?));
        } else {
            // No download has a link in it.
            files.push((format!("{name}\0link"), Vec::new()));
        }
    }
    Ok(())
}
