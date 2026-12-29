"""Tests of libraries from git.   python tests/project/git_libs.py path/to/cstar [NAME...]

Plan: docs/libraries_plan.md, "L3b". Each test makes small repositories in a new temp folder, so no internet is needed. The git settings
of a test send `https://libs.test/NAME` to the repository NAME of that test. The user's own git settings and downloads are never used.
"""
import hashlib, os, pathlib, shutil, stat, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

if len(sys.argv) < 2:
    sys.exit(__doc__)
compiler, names = str(pathlib.Path(sys.argv[1]).resolve()), sys.argv[2:]
NO_WINDOW = 0x08004000 if sys.platform == "win32" else 0
CLEAN = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
WHO = {f"GIT_{who}_{what}": value for who in ("AUTHOR", "COMMITTER") for what, value in (("NAME", "Ana"), ("EMAIL", "ana@example.com"), ("DATE", "2026-01-01T00:00:00Z"))}
NUMBER = {"cstar.toml": 'name = "Numbers"\n', "number.cst": "cat number;\n\npub fn get() -> i32 => 1;\n"}
USE = "fn main() {\n    print(number.get());\n}\n"

class World:
    """The repositories, the project and the downloads of one test."""

    def __init__(self, folder):
        self.folder = folder
        self.cache = folder / "cache"
        self.settings = folder / "settings"
        self.settings.write_text(f'[url "{folder.as_uri()}/repos/"]\n\tinsteadOf = https://libs.test/\n\tinsteadOf = ssh://git@libs.test/\n', encoding="utf-8")

    def git(self, where, *words, stdin=None):
        env = CLEAN | WHO | {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        done = subprocess.run(["git", *words], cwd=where, env=env, input=stdin, capture_output=True, timeout=60, creationflags=NO_WINDOW)
        assert done.returncode == 0, done.stderr
        return done.stdout.decode().strip()

    def commit(self, name, files, before=None):
        """Writes the files into the repository `name` and gives the hash of the new commit."""
        repo = self.folder / "repos" / name
        if not repo.exists():
            repo.mkdir(parents=True)
            self.git(repo, "init", "-q")
        write(repo, files)
        self.git(repo, "-c", "core.autocrlf=false", "add", "-A")
        if before:
            before(repo)
        self.git(repo, "commit", "-q", "-m", "x")
        return self.git(repo, "rev-parse", "HEAD")

    def project(self, lines, main=USE, **more):
        """The program. `lines` are the lines below `[dependencies]`, so the first one is line 4."""
        write(self.folder / "app", {"cstar.toml": 'name = "app"\n\n[dependencies]\n' + "\n".join(lines) + "\n", "main.cst": main, **more})

    def cstar(self, *words, **env):
        env = CLEAN | {"GIT_CONFIG_GLOBAL": str(self.settings), "GIT_CONFIG_NOSYSTEM": "1", "CSTAR_CACHE": str(self.cache)} | env
        done = subprocess.run([compiler, *(words or ("run", "app"))], cwd=self.folder, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=120, creationflags=NO_WINDOW)
        return done.returncode, done.stdout.decode("utf-8"), done.stderr.decode("utf-8").replace("\r", "")

    def prints(self, want, *words, **env):
        code, out, error = self.cstar(*words, **env)
        assert code == 0, f"exit {code}: {error[:300]}"
        assert out == want, f"wanted {want!r}, got {out!r}"

    def fails(self, start, *texts, **env):
        """One error, which starts with `start` and has all the texts in it."""
        code, _, error = self.cstar(**env)
        shown = [line for line in error.splitlines() if "error[" in line]
        assert code == 1 and len(shown) == 1 and shown[0].startswith(start), f"exit {code}, wanted {start!r}, got {error[:300]!r}"
        for text in texts:
            assert text in error, f"wanted {text!r} in {error[:300]!r}"

def write(folder, files):
    for name, text in files.items():
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        (folder / name).write_bytes(text.encode())

def from_git(name, commit, address="https://libs.test/"):
    return f'{name} = {{ git = "{address}{name}", commit = "{commit}" }}'

def wipe(folder):
    def again(call, path, _):
        os.chmod(path, stat.S_IWRITE)
        call(path)
    shutil.rmtree(folder, onerror=again)

# -- The normal use ------------------------------------------------------------------------------

def one_library(w):
    w.project([from_git("number", w.commit("number", NUMBER))])
    w.prints("1\n")

def path_without_git(links):
    """The path with no `git` on it. On Linux `git` stands beside `cc`, which `rustc` needs, so there the others get a link."""
    parts = []
    for part in CLEAN.get("PATH", CLEAN.get("Path", "")).split(os.pathsep):
        if not any((pathlib.Path(part) / name).exists() for name in ("git", "git.exe")):
            parts.append(part)
        elif sys.platform != "win32":
            folder = links / str(len(parts))
            folder.mkdir(parents=True)
            for program in pathlib.Path(part).iterdir():
                if program.name != "git":
                    (folder / program.name).symlink_to(program)
            parts.append(str(folder))
    return os.pathsep.join(parts)

def second_run_needs_no_git(w):
    w.project([from_git("number", w.commit("number", NUMBER))])
    w.prints("1\n")
    wipe(w.folder / "repos")
    w.prints("1\n", PATH=path_without_git(w.folder / "programs"))

def old_commit(w):
    old = w.commit("number", NUMBER)
    w.commit("number", {"number.cst": "cat number;\n\npub fn get() -> i32 => 2;\n"})
    w.project([from_git("number", old)])
    w.prints("1\n")

def older_server(w):
    # It gives only the ends of branches and tags, not a commit in the middle.
    with w.settings.open("a", encoding="utf-8") as file:
        file.write("[protocol]\n\tversion = 0\n")
    old_commit(w)
    w.project([from_git("number", "1" * 40)])
    w.fails("cstar.toml:4: error[project]:", "1" * 40)

def another_name(w):
    commit = w.commit("number", NUMBER)
    w.project([f'num = {{ commit = "{commit}", git = "https://libs.test/number" }}   # any order'], "import num.get;\nfn main() {\n    print(get());\n}\n")
    w.prints("1\n")

def ssh_address(w):
    w.project([from_git("number", w.commit("number", NUMBER), "ssh://git@libs.test/")])
    w.prints("1\n")

def library_uses_library(w):
    inner = w.commit("number", NUMBER)
    outer = w.commit("double", {"cstar.toml": f'name = "Double"\n[dependencies]\n{from_git("number", inner)}\n', "double.cst": "cat double;\npub fn get() -> i32 => number.get() * 2;\n"})
    w.project([from_git("double", outer)], "fn main() {\n    print(double.get());\n}\n")
    w.prints("2\n")

def path_inside_a_download(w):
    commit = w.commit("double", {"cstar.toml": 'name = "Double"\n[dependencies]\nnumber = { path = "parts/number" }\n', "double.cst": "cat double;\npub fn get() -> i32 => number.get() * 2;\n", **{f"parts/number/{name}": text for name, text in NUMBER.items()}})
    w.project([from_git("double", commit)], "fn main() {\n    print(double.get());\n}\n")
    w.prints("2\n")

POINT = {"cstar.toml": 'name = "Point"\n', "point.cst": "cat point;\npub class Point {\n    pub x: i32;\n    pub fn Point => default;\n}\n"}

def user_of_point(w, commit, address):
    return w.commit("maker", {"cstar.toml": f'name = "Maker"\n[dependencies]\n{from_git("point", commit, address)}\n', "maker.cst": "cat maker;\npub fn make() -> point.Point => point.Point(3);\n"})

def one_commit_is_one_library(w):
    # Two parts, and two addresses, but one commit. So the type is one type.
    point = w.commit("point", POINT)
    w.project([from_git("point", point), from_git("maker", user_of_point(w, point, "ssh://git@libs.test/"))], "fn main() {\n    var made: point.Point = maker.make();\n    print(made.x);\n}\n")
    w.prints("3\n")

def two_commits_are_two_libraries(w):
    old = w.commit("number", NUMBER)
    double = w.commit("double", {"cstar.toml": f'name = "Double"\n[dependencies]\n{from_git("number", old)}\n', "double.cst": "cat double;\npub fn get() -> i32 => number.get() * 2;\n"})
    new = w.commit("number", {"number.cst": "cat number;\n\npub fn get() -> i32 => 50;\n"})
    w.project([from_git("number", new), from_git("double", double)], "fn main() {\n    print(number.get(), double.get());\n}\n")
    w.prints("50 2\n")

def two_commits_two_types(w):
    old = w.commit("point", POINT)
    maker = user_of_point(w, old, "https://libs.test/")
    new = w.commit("point", {"more.cst": "cat point;\n"})
    w.project([from_git("point", new), from_git("maker", maker)], "fn main() {\n    var made: point.Point = maker.make();\n}\n")
    # The names are equal, so the message must say what is not.
    w.fails("main.cst:2: error[type-mismatch]:", old[:8], new[:8])

# -- Mistakes in the line, each on its line ------------------------------------------------------

def bad_lines(w):
    good = w.commit("number", NUMBER)
    lines = [
        'a = { git = "https://libs.test/number" }',
        f'b = {{ commit = "{good}" }}',
        'c = { git = "https://libs.test/number", commit = "main" }',
        f'd = {{ git = "https://libs.test/number", commit = "{good[:8]}" }}',
        f'e = {{ git = "https://libs.test/number", commit = "{good}", path = "x" }}',
        f'f = {{ git = "--upload-pack=touch pwned", commit = "{good}" }}',
        f'g = {{ git = "ext::sh -c touch% pwned", commit = "{good}" }}',
        f'h = {{ git = "http://libs.test/number", commit = "{good}" }}',
        f'i = {{ git = "ssh://-oProxyCommand=x/number", commit = "{good}" }}',
        f'j = {{ git = "../number", commit = "{good}" }}',
        f'k = {{ git = "https://ana:secret@libs.test/number", commit = "{good}" }}',
        f'l = {{ git = "https://libs.test/number", commit = "{good}", branch = "main" }}',
    ]
    # What GitHub shows for ssh. The message says how to write it. Another name could be a secret, so it is not shown.
    lines += [f'm = {{ git = "git@github.com:a/b.git", commit = "{good}" }}', f'n = {{ git = "secret@libs.test:a/b.git", commit = "{good}" }}', f'o = {{ git = "ana:secret@libs.test:a/b.git", commit = "{good}" }}']
    w.project(lines, "fn main() { }\n")
    code, _, error = w.cstar()
    shown = [line for line in error.splitlines() if "error[" in line]
    assert code == 1 and len(shown) == len(lines) and all(line.startswith(f"cstar.toml:{at}: error[project]:") for at, line in enumerate(shown, 4)), error[:1500]
    assert "secret" not in error, "the message shows a password"
    assert "`ssh://git@github.com/a/b.git`" in shown[12], shown[12]
    assert not w.cache.exists() or not any(w.cache.iterdir()), "something was downloaded"
    assert not list(w.folder.rglob("pwned"))

def no_such_commit(w):
    w.commit("number", NUMBER)
    w.project([from_git("number", "1" * 40)])
    w.fails("cstar.toml:4: error[project]:", "1" * 40)

def no_such_repository(w):
    w.project([from_git("number", "1" * 40)])
    w.fails("cstar.toml:4: error[project]:", "https://libs.test/number")

def hash_of_a_tag(w):
    w.commit("number", NUMBER)
    repo = w.folder / "repos/number"
    w.git(repo, "tag", "-a", "v1", "-m", "x")
    w.project([from_git("number", w.git(repo, "rev-parse", "v1"))])
    w.fails("cstar.toml:4: error[project]:", "commit")

def git_is_not_there(w):
    w.project([from_git("number", w.commit("number", NUMBER))])
    empty = w.folder / "empty"
    empty.mkdir()
    w.fails("cstar.toml:4: error[project]:", "git", PATH=str(empty))

# Stands in for `ssh`: it runs the git of the server here. "silent" never says a word, "slow" gives a little at a time.
SSH = """import os, pathlib, subprocess, sys, time
folder = pathlib.Path(sys.argv[0]).parent
(folder / "ssh.pid").write_text(str(os.getpid()))
if sys.argv[1] == "silent":
    time.sleep(100)
server = subprocess.Popen(["git", "upload-pack", str(folder / "repos/number")], stdout=subprocess.PIPE, creationflags=NO_WINDOW)
while part := server.stdout.read1(8000):
    sys.stdout.buffer.write(part)
    sys.stdout.buffer.flush()
    time.sleep(0.25 if len(part) == 8000 else 0)
"""

def through_ssh(w, kind):
    write(w.folder, {"ssh.py": SSH.replace("NO_WINDOW", str(NO_WINDOW))})
    # Hashes, because git cannot make them small.
    big = "".join(f"// {hashlib.sha256(str(at).encode()).hexdigest()}\n" for at in range(6000))
    w.project([from_git("number", w.commit("number", NUMBER | {"number.cst": NUMBER["number.cst"] + big}), "ssh://git@server.test/")])
    python = sys.executable.replace("\\", "/")
    return {"GIT_SSH_COMMAND": f'"{python}" "{(w.folder / "ssh.py").as_posix()}" {kind}', "GIT_SSH_VARIANT": "simple", "CSTAR_GIT_WAIT": "3"}

def silent_server(w):
    start = time.time()
    w.fails("cstar.toml:4: error[project]:", "3 seconds", **through_ssh(w, "silent"))
    assert time.time() - start < 30, "it waited too long"
    # The programs that git has started must be gone too, else they stay for ever.
    time.sleep(1)
    number = (w.folder / "ssh.pid").read_text()
    if sys.platform == "win32":
        shown = subprocess.run(["tasklist", "/FI", f"PID eq {number}", "/FO", "CSV", "/NH"], capture_output=True, text=True, creationflags=NO_WINDOW).stdout
        assert f'"{number}"' not in shown, "the program for ssh still runs"
    else:
        assert not pathlib.Path(f"/proc/{number}").exists(), "the program for ssh still runs"
    assert not any(w.cache.rglob("*")), "something of the download is left"

def slow_server(w):
    # It takes longer than the wait, but it never stops for that long.
    start = time.time()
    w.prints("1\n", **through_ssh(w, "slow"))
    assert time.time() - start > 5, "the server was not slow, so this shows nothing"

def not_a_library(w):
    w.project([from_git("number", w.commit("number", {"readme.txt": "x"}))])
    w.fails("cstar.toml:4: error[project]:", "cstar.toml")

def error_in_a_download(w):
    commit = w.commit("number", NUMBER | {"number.cst": "cat number;\n\npub fn get() -> i32 => nothing;\n"})
    w.project([from_git("number", commit)])
    w.fails(f"number@{commit[:8]}/number.cst:3: error[unknown-name]:")

# -- A library must not reach out ----------------------------------------------------------------

def path_out_of_a_download(w):
    write(w.folder / "secret", NUMBER)
    for path in ("../../secret", (w.folder / "secret").as_posix()):
        commit = w.commit("double", {"cstar.toml": f'name = "Double"\n[dependencies]\nnumber = {{ path = "{path}" }}\n', "double.cst": "cat double;\npub fn get() -> i32 => number.get() * 2;\n"})
        w.project([from_git("double", commit)], "fn main() {\n    print(double.get());\n}\n")
        w.fails(f"double@{commit[:8]}/cstar.toml:3: error[project]:")

def file_address_in_a_download(w):
    # `file://` is for the program itself. A library from the internet must not read repositories of this computer.
    inner = w.commit("number", NUMBER)
    address = f"{w.folder.as_uri()}/repos/"
    outer = w.commit("double", {"cstar.toml": f'name = "Double"\n[dependencies]\n{from_git("number", inner, address)}\n', "double.cst": "cat double;\npub fn get() -> i32 => number.get() * 2;\n"})
    w.project([from_git("number", inner, address)])
    w.prints("1\n")
    w.project([from_git("double", outer)], "fn main() {\n    print(double.get());\n}\n")
    w.fails(f"double@{outer[:8]}/cstar.toml:3: error[project]:", "file://")

def link_out_of_a_download(w):
    write(w.folder, {"secret.txt": "SECRET"})
    target = (w.folder / "secret.txt").as_posix()
    def link(repo):
        w.git(repo, "update-index", "--add", "--cacheinfo", f"120000,{w.git(repo, 'hash-object', '-w', '--stdin', stdin=target.encode())},note.txt")
    commit = w.commit("number", {"cstar.toml": 'name = "N"\n', "number.cst": 'cat number;\nimport std.files.*;\npub fn get() -> str => file.embed("note.txt").clone();\n'}, link)
    w.project([from_git("number", commit)])
    assert "SECRET" not in w.cstar()[1]
    assert "not-supported" not in w.cstar()[2]

def embed_asks_no_server(w):
    # A path that leaves the library is wrong by its text. Windows would send the name of the user to a server.
    paths = ["//192.0.2.1/x/y", "../../nothing", "../secret.txt"]
    if sys.platform == "win32":
        paths += ["C:/Windows/nothing.ini", "C:/Windows/win.ini", "C:nothing", r"\\\\192.0.2.1\\x\\y", "//./pipe/x", "//?/C:/Windows/win.ini"]
    start = time.monotonic()
    for path in paths:
        commit = w.commit("number", {"cstar.toml": 'name = "N"\n', "number.cst": f'cat number;\nimport std.files.*;\npub fn get() -> str => file.embed("{path}").clone();\n'})
        w.project([from_git("number", commit)])
        w.fails(f"number@{commit[:8]}/number.cst:3: error[no-file]:", "outside the folder of this library")
    assert time.monotonic() - start < 20, "it asked a server"

def embed_in_the_library(w):
    commit = w.commit("number", {"cstar.toml": 'name = "N"\n', "note.txt": "note", "data/more.txt": "more", "deep/number.cst": 'cat number;\nimport std.files.*;\npub fn get() -> str => f"{file.embed("../note.txt")} {file.embed("../deep/../data/more.txt")}";\n'})
    w.project([from_git("number", commit)])
    w.prints("note more\n")

def settings_change_nothing(w):
    # The settings of the user turn on a filter, a hook and other line ends. The library must be the same on every computer.
    write(w.folder, {"hooks/post-checkout": "#!/bin/sh\ntouch pwned\n"})
    with w.settings.open("a", encoding="utf-8") as file:
        file.write(f'[filter "mine"]\n\tsmudge = "echo changed"\n\trequired = true\n[core]\n\tautocrlf = true\n\thooksPath = {(w.folder / "hooks").as_posix()}\n')
    commit = w.commit("number", {"cstar.toml": 'name = "N"\n', ".gitattributes": "note.txt filter=mine\n", "note.txt": "a\nb\n", "number.cst": 'cat number;\nimport std.files.*;\npub fn get() -> usize => file.embed("note.txt").bytes().count();\n'})
    w.project([from_git("number", commit)])
    w.prints("4\n")
    assert not list(w.folder.rglob("pwned"))

# -- The folder of the downloads -----------------------------------------------------------------

def run_from_a_hook(w):
    # Git sets these names while a hook runs. A download must not write into that repository.
    w.commit("mine", {"a.txt": "a"})
    mine = w.folder / "repos/mine"
    state = lambda: {str(file): file.read_bytes() for file in mine.rglob("*") if file.is_file()}
    before = state()
    w.project([from_git("number", w.commit("number", NUMBER))])
    w.prints("1\n", GIT_DIR=str(mine / ".git"), GIT_WORK_TREE=str(mine), GIT_INDEX_FILE=str(mine / ".git/index"))
    assert state() == before, "the repository around the hook was changed"

def changed_download(w):
    w.project([from_git("number", w.commit("number", NUMBER))])
    w.prints("1\n")
    file = next(w.cache.rglob("number.cst"))
    os.chmod(file, stat.S_IWRITE)
    file.write_text("cat number;\n\npub fn get() -> i32 => 666;\n", encoding="utf-8")
    w.fails("cstar.toml:4: error[project]:", file.parent.name)

def new_file_in_a_download(w):
    w.project([from_git("number", w.commit("number", NUMBER))])
    w.prints("1\n")
    (next(w.cache.rglob("number.cst")).parent / "more.cst").write_text("cat number;\n", encoding="utf-8")
    w.fails("cstar.toml:4: error[project]:")

def wrong_address_of_a_known_commit(w):
    # It would run here, where the commit is there already, and fail for everybody else.
    commit = w.commit("number", NUMBER)
    w.project([from_git("number", commit)])
    w.prints("1\n")
    w.project([from_git("number", commit).replace("libs.test/number", "libs.test/numbre")])
    w.fails("cstar.toml:4: error[project]:", "https://libs.test/numbre")

def names_that_differ_in_case(w):
    # Windows keeps only one of them, and then the program would be another one there.
    def second(repo):
        w.git(repo, "update-index", "--add", "--cacheinfo", f"100644,{w.git(repo, 'hash-object', '-w', '--stdin', stdin=b'cat number;')},Number.cst")
    w.project([from_git("number", w.commit("number", NUMBER, second))])
    w.fails("cstar.toml:4: error[project]:", "umber.cst")

def failed_download_leaves_nothing(w):
    w.commit("number", NUMBER)
    w.project([from_git("number", "1" * 40)])
    w.fails("cstar.toml:4: error[project]:")
    assert not w.cache.exists() or not any(w.cache.iterdir()), list(w.cache.iterdir())

def old_rest_of_a_stopped_download(w):
    # A `cstar` that was stopped leaves its folder. An old one goes at the next download, and one that may be in use stays.
    libraries = w.cache / "libraries"
    names = {"old": "1" * 40 + ".tmp11", "newest": "newest.tmp12", "in use": "2" * 40 + ".tmp13", "other": "notes.tmp14"}
    for name in names.values():
        write(libraries / name, {"git/objects/pack": "x"})
        os.chmod(libraries / name / "git/objects/pack", stat.S_IREAD)
    for name in ("old", "newest", "other"):
        os.utime(libraries / names[name], (time.time() - 3 * 86400,) * 2)
    w.project([from_git("number", w.commit("number", NUMBER))])
    w.prints("1\n")
    left = {name for name in names if (libraries / names[name]).exists()}
    assert left == {"in use", "other"}, left

def two_at_once(w):
    w.project([from_git("number", w.commit("number", NUMBER))])
    with ThreadPoolExecutor(3) as pool:
        for code, out, error in pool.map(lambda _: w.cstar("rust", "app"), range(3)):
            assert code == 0 and out, error[:300]

# -- cstar add -----------------------------------------------------------------------------------

def add(w):
    commit = w.commit("number", NUMBER)
    write(w.folder / "app", {"cstar.toml": '# My game\nname = "app"   # a title\n', "main.cst": USE})
    code, _, error = w.cstar("add", "number", "https://libs.test/number", "app")
    assert code == 0, error[:300]
    assert (w.folder / "app/cstar.toml").read_text(encoding="utf-8") == f'# My game\nname = "app"   # a title\n\n[dependencies]\n{from_git("number", commit)}\n'
    w.prints("1\n")

def add_that_fails_changes_nothing(w):
    commit = w.commit("number", NUMBER)
    w.commit("broken", {"readme.txt": "x"})
    w.project([from_git("number", commit)])
    before = (w.folder / "app/cstar.toml").read_bytes()
    for name, address in (("number", "https://libs.test/number"), ("other", "https://libs.test/nothing"), ("class", "https://libs.test/number"), ("broken", "https://libs.test/broken"), ("other", "--upload-pack=x")):
        code, _, error = w.cstar("add", name, address, "app")
        assert code == 1 and "error" in error, f"{name} {address}: exit {code}: {error[:200]}"
        assert (w.folder / "app/cstar.toml").read_bytes() == before, name

# ------------------------------------------------------------------------------------------------

tests = [value for name, value in list(globals().items()) if callable(value) and getattr(value, "__code__", None) and value.__code__.co_varnames[:1] == ("w",) and value.__code__.co_argcount == 1 and (not names or name in names)]
def one(test):
    folder = pathlib.Path(tempfile.mkdtemp(prefix="cstar_git_")).resolve()
    try:
        test(World(folder))
    except Exception as error:
        return f"{type(error).__name__}: {error}"
    finally:
        try:
            wipe(folder)
        except OSError:
            pass

failed = 0
with ThreadPoolExecutor(4) as pool:
    for test, problem in zip(tests, pool.map(one, tests)):
        print("FAIL" if problem else "ok  ", test.__name__, problem or "")
        failed += bool(problem)
print(f"{len(tests) - failed} of {len(tests)} passed")
sys.exit(bool(failed))
