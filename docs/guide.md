# The ez guide

This is the reference for ez's commands. The [README](../README.md) has the
install steps and a quickstart; [LAWS.bend](../LAWS.bend) lists what ez
guarantees, one file under `laws/` for each.

Every subcommand needs `bend` and `git` on PATH. `ez help` or `ez --help`
prints the command list, and `ez help test` or `ez test --help` the flags of
one command. `ez --version` or `ez -V` prints which ez this is, with the short
commit it was built from when nix built it. The Bend runtime takes its own options only between `+RTS` and
`-RTS` (`ez +RTS --threads 4 -RTS lock`), or from the `BENDRTS` variable;
every other word is ez's, so `ez --threads 4` is an unknown flag.
Everything after a `--RTS` reaches ez untouched, `+RTS` included, which is how
`ez tool run` hands runtime options to the program it starts.

Every command exits 0 on success and 1 on any failure ez detects, except
`ez run` and `ez tool run`, which exit with the program's status.
A command that refuses writes nothing.

- [init](#init)
- [The ledger](#the-ledger)
- [Adding a dependency](#adding-a-dependency)
- [Lock](#lock)
- [Upgrade](#upgrade)
- [Fetch and vendoring](#fetch-and-vendoring)
- [Check, build and run](#check-build-and-run)
- [Tools](#tools)
- [The hub](#the-hub)
- [Publish](#publish)
- [Tree](#tree)
- [Doctor](#doctor)
- [Workspaces](#workspaces)
- [Nix](#nix)
- [Prove and test](#prove-and-test)

## init

`ez init [name] [entry.bend] [--description TEXT]` scaffolds a project the
way `cargo new` does: `ez.toml`, `.gitignore`, the entry, and a library under
`src/` that the entry imports.

```
$ ez init demo --description "a demo"
$ cat main.bend
# demo: a demo
import Base
import ./src/lib.bend as Lib

def main() -> IO(Unit):
  IO.print(Lib.greeting())
$ ez run
hello
```

- The name defaults to `app` and the entry to `main.bend`.
- The entry opens with `# <name>: <description>`. The hub describes a package
  by the first line of its first file by path, and `main.bend` comes before
  `src/`, so this is the line the hub shows once the package is published
  (see [Publish](#publish)). With no `--description` the line is
  `# <name>: TODO describe <name>`, to be edited before then. A description
  is one line; one holding a newline is refused.
- `src/lib.bend` is written only with an entry at the project's top, where
  `./src/lib.bend` finds it, and only when nothing is there yet. An entry in
  a directory of its own, such as `ez init app src/main.bend`, is written
  alone.
- An entry or a `src/lib.bend` that is already there is never written over,
  and neither gets the description then.
- The layout is a default for new projects, not a rule: any entry the ledger
  names works, and `ez doctor` does not check where files are.
- It never writes over a project. In a directory that already has an
  `ez.toml` it exits 1 and writes nothing.
- It is the only command that makes a ledger. In a directory with no
  `ez.toml`, `ez add`, `ez remove`, `ez fetch` and `ez lock` (with or without
  `--upgrade`) exit 1 and write nothing, and `ez check`, `ez build` and
  `ez run` exit 1 and start nothing.
- It refuses a name or entry that a ledger cannot carry (see below), and a
  description holding a newline, and then writes nothing.

The `.gitignore` it writes holds `.ez/*`, `!.ez/lib` and `.ez/lib/*`, which
the vendoring allowlist needs (see [Fetch and vendoring](#fetch-and-vendoring)).

## The ledger

`ez.toml` is the ledger. It says what the project asks for: each direct
dependency and tool, by its version on the hub, or by a git repository and a
tag or commit. `ez.lock.toml` holds what each of those resolved to, its hash
and its commit among them, as uv's and cargo's locks do. Every command reads
the two together, so commit both. Reading them never picks a version: only
`ez add` and `ez lock --upgrade` move a pin, and Bend imports what the pin
names.

A ledger with a hub package, and a dependency vendored from a repo that never
published:

```toml
[package]
name = "myapp"
entry = "src/main.bend"
bin = "src/main.bend"
[deps]
[deps.snap]
hub = "snap@1.6.0.0"
[deps.wire]
git = "https://github.com/owner/repo"
tag = "v1.0"
entry = "src/lib.bend"
```

- `[deps.*]` is a package. It is imported, and `ez fetch` puts it on
  `BEND_LIB`.
- A dependency with no `git` key lives on the hub.
- `entry` is there when you chose the file, on `ez add`'s command line or by
  hand. Without it the package's own is used.
- A CLI is a `[tools.*]` pin, and the project does not import it (see
  [Tools](#tools)). The packages of one pinned by a hub name are in the lock,
  so `ez fetch` puts them on `BEND_LIB` too.
- `bin` is the file the tool commands build. With no `bin`, that is the entry.
- `publish-as` and `version` name the package on the hub when it is published
  (see [Publish](#publish)). `version` may be left out and given to
  `ez publish --version` instead. `ez init` writes neither.

Paths in the ledger use forward slashes, on every system: write
`src/main.bend`, not `src\main.bend`.

A project whose lock is gone can be locked again from the ledger. A hub name
and a commit then resolve to what they did before, and a tag to the commit it
names now. The exception is a git package pinned before bend 2.0.40 that has a
README: it gets the hash it would have today, which its import lines do not
name (see [Adding a dependency](#adding-a-dependency)).

`ez add`, `ez remove` and `ez lock --upgrade` change only the lines of
`ez.toml` they have a reason to. A comment directly above a header belongs to
that section, and one directly above a key to that key: it moves with it and goes
with it. A comment with a blank line under it stands alone and stays, unless it
is among the keys of a section that is removed, which it goes with. The ones
above the first section and at the end of the file always stay.

[formats.md](formats.md) defines every key of `ez.toml` and `ez.lock.toml`, and
says what [rewriting one](formats.md#rewriting-these-files) keeps.

### What ez will write

`ez init`, `ez add`, `ez remove` and `ez lock --upgrade` write only a ledger
that reads back as what they meant to write. Each refuses, with
exit 1 and nothing written, a ledger where:

- a name or value holds `"`, `\` or a control character other than a tab;
- a dependency was resolved to no hash;
- a git source names no repo or no root.

So `ez init 'my"app'` refuses. A hand-edited ledger that holds such a value, as
in `entry = 'src\main.bend'` or `version = "1\r"`, is refused when it is read:
every command that reads it says which key it is. The other two cases cannot
come from a ledger ez read, so they only meet values you typed or edited in.

## Adding a dependency

`ez add <target> [ref] [entry.bend] [--rename NAME] [--package NAME]
[--workspace]` vendors a
git package and records it in the ledger. On success it prints the import line
for the entry's path inside the package, the line `ez publish` prints.
`ez add <name>[@<version>] [entry.bend]` records a hub package by its name
instead (see "Named imports" below). With no version it takes the newest:

```bash
ez add ezjson                        # records ezjson@1.5.0.0
```

A dependency that `ez.toml` already has, added again at another version, stays
where it is, so only its own lines change. A new one is written after the others.

### Targets

`ez add` and the tool commands read a target the same way:

- A target with `://` in it, or starting `git@`, is a git URL and is kept.
- A target starting `/`, `./`, `../` or `~/` is a path.
- `owner/repo`, exactly two segments of letters, digits, `-`, `_` and `.`,
  neither of them `.` or `..`, is `https://github.com/owner/repo`, unless the
  second segment ends in `.bend`. So `vercel/next.js` is GitHub and
  `src/main.bend` is a path.
- Anything else is a path. The empty word is refused.
- A path that bend reads as a hub package's `<name>@<version>` (a-z, 0-9 and
  `-`, 1 to 64 characters, then `@` and four numbers like `1.0.0.0`) is that
  package on the hub. A git URL, `git@host:path` or `owner/repo` never is.
  Write `./` in front of a directory with such a name.
- For `ez add`, a hub package's name alone (`ezjson`) is its newest version on
  the hub, unless a file or directory of that name is where ez runs, which is
  then the path it names (`laws/BareNameAddsNewest.bend`). In a workspace, a
  package another member records and this one does not takes the version
  recorded there. The name of a member is refused: a member is depended on by
  a section (see [Depending on a member](#depending-on-a-member)).

A relative path is recorded as it was given, relative to the project, which
is the directory ez runs in, since every command reads `ez.toml` from there.
An absolute one stays absolute, and a leading `~/` is expanded. `ez add`,
`ez lock`, `ez fetch` and `ez lock --upgrade` all read a relative `git` from
the project, so a project and a sibling repo moved together still lock to the
same bytes.

### Refs

With no ref, `ez add` pins:

1. the greatest semver-ish release tag on the remote (`v1.9.0` beats
   `v2.0.0-rc1`);
2. with no release, the greatest pre-release;
3. with no semver-ish tag at all, the remote's default branch, as its `HEAD`
   names it. A remote whose `HEAD` names no branch is refused.

A named ref resolves exactly: `refs/tags/<ref>` first, then
`refs/heads/<ref>`. So a tag beats a branch of the same name, and `main`
never resolves to `feature/main`. A 40-hex ref is used as the commit without
asking the remote. The tag or branch is recorded as `tag`, which
`ez lock --upgrade` re-resolves.

### A package of a repository

A repository can hold several packages: the one its own `ez.toml` names, and
one in each directory whose `ez.toml` has a `[package] name`, such as the
members of a [workspace](#workspaces). `ez add` takes the one at the top.
`--package` takes others, by their names, and may be given more than once:

```bash
ez add acme/web                                   # the package at the top
ez add acme/web --package parse                   # the one named parse
ez add acme/web --package parse --package print   # two of them
```

- With no ref, a package named so is taken at the newest of its own tags, its
  name, a dash and a version: `parse-v1.2.0`. The newest is chosen as under
  [Refs](#refs). A package with no such tag is taken where an add with no
  `--package` would be, so `--package web` takes `v1.4.0`.
- With a ref, it is taken there: `ez add acme/web v1.4.0 --package parse`.
- Each package has a section of its own in ez.toml, under its own name. Adding
  it again moves it to its newest tag, and leaves the others as they are.
- A name the repository does not have is refused, with the names it has. So is
  a repository with no package at its top, when no `--package` is given.
- In a workspace a repository has one commit, so with no ref a package takes
  the one a member already records (see [Workspaces](#workspaces)).
- Packages are added one after another. The first refusal stops the command,
  and the ones added before it stay.
- `--package` does not go with an entry file, which says itself which package
  it is of, nor with a hub package. `--rename` goes with one `--package`.

ez.toml records the package by its entry (`laws/AddTakesOnePackage.bend`):

```toml
[deps.parse]
git = "https://github.com/acme/web"
tag = "parse-v1.2.0"
entry = "libs/parse/main.bend"
```

### Packages that come along

A package can import other packages of its own repository. They come along with
it, so `ez add acme/web` is enough, and ez.toml names only `web`
(`laws/MembersComeAlong.bend`).

- When the hub does not serve a hash that a git package imports, `ez lock`
  looks for it in that package's repository, at the same commit, and checks
  the files against the hash. A hash no package there has is refused.
- The lock records what came along as `[deps.<hash>]`, and `ez fetch` and nix
  lay it as they do every git package. `ez tree` shows it by its directory,
  under what imports it.
- It moves with the package that brought it, and leaves the lock once no
  dependency is at its commit.
- To import one of them yourself, add it: `ez add acme/web --package parse`.

Two packages of one repository can be taken at different tags. When a package
both bring along differs between the two, the lock has it twice, and ez says so
with the commands that leave one
(`laws/LockNamesPackagesOfTwoCommits.bend`):

```text
libs/parse of https://github.com/acme/web: locked at 2 versions, whose types do not mix
  at v1.4.0, with web
  at print-v1.2.0, with print
  to have one: `ez add https://github.com/acme/web v1.4.0 --package print`, or `ez add https://github.com/acme/web print-v1.2.0 --package web`
```

Like the note under [Two versions of one package](#two-versions-of-one-package),
`ez doctor` says it every time, and the other commands when the lock changes.

### Entry

With no entry, `ez add` reads `[package] entry` from that revision's
`ez.toml`, then `[package] bin` when `entry` is absent, then `main.bend`. An
entry given on the command line is used as given. It refuses:

- an entry the revision does not hold;
- a package whose imports climb out of the checkout;
- a package with a file under a directory named `license`, in any case, as
  bend 2.0.27 does.

The package is walked from the files of the checkout itself, so its hash, the
files laid under `BEND_LIB` and their manifest all come from one reading of
it. Like `bend --publish` in 2.0.27, the walk takes along every file named
exactly `LICENSE` beside a file of the package, and the hash covers it.

Like `bend --publish` in 2.0.40, it also takes along the file named exactly
`README.md` beside the entry, at `README.md` in the package, and no README
beside any other file; a README over 65536 bytes, the most the hub takes, is
refused, as bend refuses it before it mines.

A dependency pinned before bend 2.0.40 has a hash that does not cover its
README, and one pinned before 2.0.27 a hash that covers neither its README
nor its `LICENSE` files. ez keeps that recorded name, as cargo and uv keep a
checksum they recorded: when the full manifest does not match the name,
`ez lock` and `ez lock --upgrade` judge such a checkout without its README,
and, when that does not match either, without its README and its `LICENSE`
files. Only a new `ez add` takes the new rule. When the lock that recorded the
name is gone, or never had it, `ez lock` takes the one your sources import
(`laws/LostNameReadFromImports.bend`): if a committed `.bend` file imports the
checkout by one of those older names, the lock keeps it, and otherwise the
dependency gets today's name. So to depend on a package that a bend before
2.0.40 published, by the name the hub serves, write its section in ez.toml
with its repo and tag or commit, import it by that name, commit the file, and
run `ez lock`.

### Naming

The dependency is named the way cargo names one, never after its entry.
The first rule that applies wins:

1. `--rename NAME`, like `cargo add --rename`, records it under `NAME`,
   which must be a TOML bare key. See "Two versions of one package" below.
2. A package the ledger already records keeps the name it has there, so adding
   it again replaces that entry.
3. A target that is an ez project is named by the `[package] name` of its
   `ez.toml` at the fetched rev, when that is a TOML bare key (letters,
   digits, `-`, `_`). A name that is not one falls through rather than being
   refused. An entry in a directory with a package of its own is named by the
   nearest such `ez.toml` above it.
4. A package under the top of its repository is named by its directory.
5. `owner/repo` or a URL is named by the repository (`[deps.repo]`, any
   `.git` dropped).
6. A path is named by its directory.

A name the ledger gives to another package stops `ez add` with exit 1 and
leaves the ledger as it was, unless `--rename` asks for that very name. Then
the add takes that entry's place (see "Trying an unreleased version"). An
entry for a workspace member is never replaced.

### Two versions of one package

A project can import two versions of a package. They are two packages to
bend, so their types do not mix. Each has a name of its own in ez.toml:

```
ez add snap@1.6.0.0
ez add snap@1.3.0.0 --rename snap-old
```

- `--rename` with a name ez.toml does not have adds the version. The one it
  had stays, and so do the lines that import it.
- `--rename` with a name ez.toml has replaces that one, and moves the lines
  that import it.
- With no `--rename`, an add replaces the version ez.toml has. When it has
  more than one, `ez add` refuses and lists their names.
- The same version, or the same commit and entry file of a git repo, is
  refused under a second name.

In a workspace, an add replaces one version in every member that has it,
whatever name each gives it, and leaves the others. A git repo still has one
commit across a workspace, so a second commit of it is refused there.

You can also get two without asking. A library names the exact version of each
package it imports, so your project and a library of yours can import
different releases of a third. When `ez add`, `ez remove` or `ez lock` writes
a lock that holds two versions of a package, and there is a command that may
leave one, it says so (`laws/LockNamesDoubledPackages.bend`):

```text
ezhttp: locked at 2 versions, whose types do not mix
  ezhttp@0.32.0.0 is imported by ezmcp@0.8.0.0
  ezhttp@0.33.0.0 is imported by this project
  to have one: `ez add ezhttp@0.32.0.0`, or `ez lock --upgrade --package ezmcp` if a newer ezmcp imports ezhttp@0.33.0.0
```

It is a note: the lock is written and the command succeeds. It matters when a
value goes from one to the other, a request of your ezhttp to a function of
ezmcp here. bend then refuses the program, and names the other version by its
hash, as in `expected : 0x61e6b2a4961c50f70b76d00c308ec16e/src/http.Request`.
`[names]` in ez.lock.toml says which version a hash is.

- `ez doctor` lists every package that is there at more than one version, and
  does so each time.
- The other commands say it only when the lock changes, and only of a package
  you can do something about: with `ez add`, for a version your own files
  import, or with `ez lock --upgrade --package`, for a dependency in ez.toml.
  They leave out two versions that you keep yourself, as with `--rename`, and
  a package that only the libraries of your libraries disagree on.
- Only the project's own program counts. A tool in ez.toml is built on its
  own, so a version only a tool imports is not mentioned.
- Only packages with a hub name count, and those that [came
  along](#packages-that-come-along) with a git dependency. ez does not guess
  that two packages it knows by hash alone, or two you added from git, are
  versions of one. `ez tree` shows everything each package imports.

### The lock

`ez add` writes `ez.lock.toml` too, as `uv add` does. Once the
dependency is recorded it runs a plain `ez lock` over the ledger it writes, and
writes the lock last, in the same command. A plain lock moves no pin, so every
other dependency and tool keeps the pin it had, and only what the add changed
is new. Trees already under `BEND_LIB` are read from there, and the package the
add fetched is not fetched again. So a nix build from the lock (`mkPackage`,
`bendLib`) needs no `ez lock` after `ez add`.

`ez lock` reads only the `.bend` files `git ls-files` lists, so the lock pins
the new package at once, but lists its files only when a listed file imports
it. When none does, because the file that imports it is untracked or not
written yet, `ez add` says so:

```text
ez: no .bend file git lists imports 0x… yet, so ez.lock.toml does not list its files. Import it, `git add` the file, and run `ez lock`.
```

When the lock refuses, the add refuses too and writes nothing, so ez.toml and
ez.lock.toml always agree. It refuses where `ez lock` would: outside a git
repository, for a `[tools.*]` pin with no `rev` or `tag`, and when a listed
file imports a hash the new ledger does not name.

### Moving a dependency to another version

Adding a dependency the ledger already has, at another version or ref, moves
it. The ledger's entry takes the new pin, and every import line that names the
old one, by its hash or by its `<name>@<version>`, names the new one, in the
same command:

```bash
ez add ezsys@0.2.0.0                 # was ezsys@0.1.0.0
ez add ezsys                         # to the newest there is
```

```text
import ezsys@0.2.0.0/main.bend as Main
ezsys: imports now name ezsys@0.2.0.0
```

The files rewritten are the `.bend` files `git ls-files` lists, the ones the
lock reads, and only the import lines that name the old version change. A file
git does not list keeps its old import, so `git add` it first. A tree under
`.ez/`, a vendored package, is never rewritten, since its hash covers its
bytes. `ez lock --upgrade` moves dependencies the same way, a git one to what
the remote has now and a hub one to its newest version (see
[Upgrade](#upgrade)).

### Trying an unreleased version

To build against a commit of a package before it is on the hub, put the commit
in the hub version's place. `--rename` with the name ez.toml has says so:

```bash
ez add Emerging-Patterns/ezjson my-branch --rename ezjson
```

```text
my-branch is 78241e66676e9eb12a907ae5cdbda3841eaf43c5
import 0x352515c783ed5814f606bb526adb224a/main.bend as Main
ezjson: imports now name 0x352515c783ed5814f606bb526adb224a
```

Name the branch or the commit: with neither, an add takes the newest tag, which
is a release. A checkout works too, as `ez add ../ezjson my-branch --rename
ezjson`, for what is committed there. Once the version is released, put it back
the same way, and the imports name it again:

```bash
ez add ezjson@1.6.0.0 --rename ezjson
```

In a workspace, every member that has the replaced version changes with it.
Without `--rename` the add is refused, so nothing is replaced by accident. To
keep both, give `--rename` a new name.

When the name goes over to another package, `ez add` says which it was and
which it is now, and, for an entry the workspace shares, who takes it from
there:

```
ez.toml: the workspace's snap was snap@1.6.0.0, now ezjson@1.14.0.0; taken from there by the root, libs/a, libs/b
```

Another package is another hub name, or another repository or folder. A new
version or commit of the same one is not said.

In a workspace the move is for every member: see "Workspaces" below.

### What a refused add leaves

Whatever stops it, `ez add` writes nothing: not the ledger, not
`.gitignore`, and no tree, not even in `BEND_LIB`. With no ledger, one that
does not parse, a target that names nothing, or a `--rename` refused by the
ledger alone, it stops before asking the remote anything.

### Remove

`ez remove <name>` drops the dependency from the ledger, and from the
`.gitignore` allowlist with it. A vendored dependency's committed tree,
`.ez/lib/<hash>`, is removed too, unless another dependency still names that
hash. A name the ledger does not have stops `ez remove` with exit 1, and it
writes nothing, as `cargo remove` does.

Like `ez add`, `ez remove` then writes the lock a plain `ez lock` writes over
the ledger it leaves, in the same command. A listed `.bend` file
that still imports the dependency makes that lock refuse, and the remove with
it, writing nothing: drop the import first.

In a workspace the files that count are those of the package the command runs
in. The remove stops when it would leave one of them an import that `ez doctor`
calls drift and did not before, even when another package records the same
dependency. So a dependency on another member stops it while a file imports the
member by its hash. A file that imports the member by the name it publishes
under doesn't, since that name needs no section. What only other packages
import doesn't stop it either. The refusal names the first three files and
counts the rest.

For a dependency a workspace shares, see [Sharing a dependency's
version](#sharing-a-dependencys-version).

## Lock

`ez lock` resolves every import and writes `ez.lock.toml`. Its output is a
function of the ledger and the committed tree, so someone who has just cloned
your repo can run `ez lock` and get your lock back to the byte, without
re-running `ez add`.

A dependency may be declared by hand with only what it asks for. `ez lock`
finds the rest and writes it to the lock, and ez.toml stays as you wrote it:

```toml
[deps.snap]
hub = "snap@1.6.0.0"

[deps.ezjson]
git = "https://github.com/Emerging-Patterns/ezjson"
tag = "v1.5.0"
```

Only a section with no pin is looked up, and only when the lock has none for
it. Changing `tag` there and running `ez lock` again moves that dependency and
no other. A git section needs a `tag` or a `rev`. It may also give `entry`, the
file to use; without one it is the package's own. Import lines name a git
package by its hash, which is in the lock's `[deps.<name>]`. When a file
already imports the old hash the lock refuses: put the old tag back and use
`ez add`, which moves the import lines too.

ez writes ez.toml and ez.lock.toml through [eztoml](https://github.com/Emerging-Patterns/eztoml)'s
renderer, which writes the table each dotted header implies and no blank
lines. A package's tables are headed by its bare hash:

```toml
[lock]
version = "2"
hub = "https://hub.bend-lang.com"
[packages]
[packages.0x7e63a5b990a375c304ed462c071214a6]
[packages.0x7e63a5b990a375c304ed462c071214a6.source]
kind = "git"
url = "https://github.com/owner/repo"
rev = "16773c0aa9914b5f04d062469d50100111eb9c9c"
entry = "src/lib.bend"
root = "."
narHash = "sha256-..."
tag = "v1.0"
[packages.0x7e63a5b990a375c304ed462c071214a6.files]
LICENSE = "309f5aae..."
"src/lib.bend" = "fff16a9f..."
```

A ledger or lock in the layout ez wrote before 1.1, with a quoted hash
(`[packages."0x…".source]`) and a blank line before each table, reads to the
same model, and the next `ez lock` or `ez add` writes it in this layout.
`bootstrap.sh` reads both. An ez older than 1.1 reads this layout too (its
`ez fetch` and `ez check` work), but its `ez doctor` calls the lock out of
date, and its `ez lock` writes the old layout back.

What it reads:

- the ledger;
- the `.bend` files `git ls-files` lists, so it refuses outside a git
  repository;
- the committed trees under `.ez/lib`;
- each git dependency's files at its ledger `rev`;
- hub content.

It takes the hub imports of every listed file and follows no local import, so
an untracked file never reaches the lock, even one a tracked file imports. It
does not record the bend that ran it, and without `--upgrade` it never writes
`ez.toml`.

Checks:

- Every package is checked against its `0x` name and every file against its
  sum, whatever it was read from.
- A tree already under `BEND_LIB` is judged as the same bytes cloned at the
  ledger's `rev` with the ledger's `narHash`.
- A git dependency whose tree is not under `BEND_LIB` at the ledger's `rev`
  is fetched, checked against `narHash`, and left there once the lock is
  written.
- A hub package is read from its tree under `BEND_LIB` when the lock being
  rewritten already records it from the same hub and the tree passes the
  checks above. Otherwise it is fetched from the hub, and left there once the
  lock is written. So relocking a project whose packages are all in place needs
  no network for them, and neither does the build after a lock.
- A tree with no `manifest` file beside it, which is how bend leaves a package
  it fetched itself, is read by the files the lock records for it. `ez fetch`
  and `ez doctor` read one the same way.
- A hash neither the ledger nor the lock names is fetched from the hub. When the hub does
  not have it, the lock says the ledger does not name it and exits 1.
- A lock whose hashes, paths or values would not read back (a repeated hash,
  or a `"`, `\` or newline in one) is refused, and so is a package with a
  file whose path holds `=`.

A fetch or a check that fails stops the lock with exit 1, and a lock that
stops writes nothing: not the lock, and no tree.

Dependency pins: `ez lock` records what every `[deps.*]` section resolved to
in `ez.lock.toml` under the same name, imported or not. A lock written before
ez did this is out of date once, and `ez lock` brings it up to date without
moving a pin.

A `[deps.*]` or `[tools.*]` section may leave out what the lock holds for it:
the hash, the commit a tag names, the root, the NAR hash and a dependency's
entry. Every command reads the two files together. If you edit the version,
tag or repo of such a section, the lock no longer answers it. `ez lock`
resolves it again, and so do `ez add` and `ez remove` before they do their own
work, so they run in a project that has no lock yet
(`laws/EditResolvesOpenAsks.bend`). Every other command stops, names it and
says to run `ez lock`. For a tool those are `ez tool run`, `install`,
`upgrade` and `sync`, and its `entry` and `bin` count as well
(`laws/EditedToolPinRefused.bend`).

Every ez.toml that `ez add`, `ez remove` and `ez lock --upgrade` write leaves
them out (`laws/WrittenLedgerIsAsks.bend`). An older ez wrote them all, and
such a file keeps working as it is. The first of these commands that writes it
trims every section at once, in the same step that writes the pins to the
lock. It keeps a git dependency's `entry`, since the file does not say whether
you chose it. Delete the line if you did not. An older ez cannot read a
trimmed ez.toml: it stops at a section with no hash, so move everyone who
works on the project to this one first.

Tool pins: `ez lock` records each `[tools.*]` pin in `ez.lock.toml`
(`[tools.bolt]`, say). For one with a `hub` name it asks the hub for the hash,
and records the package and everything it imports. For one with a `git` key it
records the `rev` and `narHash` of the ledger's pin, or the ones its `tag` or
`rev` resolves to. A `git` section with neither stops `ez lock` with exit 1 and
names the command that fills it, `ez lock --upgrade --package bolt`.

## Upgrade

`ez lock --upgrade` moves hub dependencies and hub tools to their newest
versions, re-pins git ones, then writes the lock. `--package NAME`
limits that to one dependency or one tool, and every other ledger entry keeps
its version, rev, tag and hash.

- A `tag` is re-resolved. To take a newer one, add the package again: `ez add
  acme/web`, or `ez add acme/web --package parse`.
- A dependency with only a `rev` moves to the default branch tip when the
  pinned commit is an ancestor of it, and stays a commit pin. Otherwise the
  upgrade refuses.
- A hub dependency moves to the version the hub calls newest, and every import
  line that names it moves with it. To take another version, use
  `ez add <name>@<version>` (see [Adding a dependency](#adding-a-dependency)).
  Do not edit the version in ez.toml first: both move the imports from the
  version ez.toml records.
- A hub dependency under a name of its own, `[deps.snap-old]` for a `snap`,
  stays, since that is how a project keeps an older version. `--package
  snap-old` moves it. Two names for one version stop the upgrade, since the
  same import lines would move for both: `ez remove` one of them first.
- A tool pinned by its hub name moves the same way, and keeps its `entry` and
  `bin`. One under a name of its own, `[tools.bolt-old]` for a `bolt`, stays
  until `--package bolt-old` names it. To take another version, edit it in
  ez.toml and run `ez lock`.
- An empty tool pin is filled, its tag re-resolved and its `narHash` filled,
  the way a git dependency's is.
- A pinned commit whose tree no longer hashes to the pin is a drift, and
  stops the upgrade.

The upgrade itself fetches only the dependencies it re-pins. The lock it then
writes fetches any other git dependency whose tree is missing, the way a
plain `ez lock` does.

When a hash moves:

- A dependency marked `vendor` is laid out again under `.ez/lib/<new hash>`,
  its old tree is removed, and the `.gitignore` allowlist follows it. Any
  other moved tree is left under `BEND_LIB`.
- An import line that starts `import <old>/`, at column 0, is rewritten to
  start `import <new>/`, and no other line changes.

A tag that moved changes the lock and the import lines, and ez.toml still names
the tag. A dependency pinned by its commit alone has the new `rev` written into
ez.toml. The upgrade and the lock are one plan: `ez.toml` is written once, then
`.gitignore`, the rewritten sources and the lock. An upgrade that stops, or a
lock after it that stops, writes nothing at all.

## Fetch and vendoring

### Fetch

`ez fetch` fills `BEND_LIB` from the lock, as `uv sync --frozen` does. Before
it lays anything it checks every file against the lock's sum, every package
against its name, and every git checkout against the `narHash` the lock
records. It refuses with exit 1, writing nothing, when there is
no `ez.toml` or no lock, or when any check fails; a refused fetch lays no
tree, and removes none already under `BEND_LIB`.

`BEND_LIB` defaults to `.ez/lib`. bend looks in `~/.bend/lib` when it is
unset, so set it when you run `bend` yourself.

### Vendoring

A dependency is committed with the project when its ledger entry says
`vendor = true`. Its tree lives under `.ez/lib/<hash>`, and the hash is named
in `.gitignore`. Without `vendor = true` the tree is not committed, and
`ez fetch` or `ez lock` fills it in.

`ez add` records a new dependency without `vendor`; you set it by hand.
Adding the dependency again keeps it, lays the new tree under
`.ez/lib/<hash>` rather than `BEND_LIB`, and removes the old committed tree
when the hash moved and no other dependency names it.

### The .gitignore allowlist

The allowlist is derived from the ledger. After `ez add`,
`ez remove` or `ez lock --upgrade`:

- the `!.ez/lib/<hash>` lines of `.gitignore` are exactly the hashes of the
  dependencies marked `vendor = true`, each once, in the order the ledger
  first names them;
- every other line is left as it was, blank lines included;
- a missing hash is written where the first allowlist line was, or at the end
  of the file, and a hash the ledger no longer vendors is dropped;
- the file is only written when this changes it.

ez counts as its own any `!` line under `.ez/lib/`, however it is spelled (a
leading or trailing `/`, surrounding blanks), and writes the ones it keeps as
`!.ez/lib/<hash>`.

The allowlist needs `.ez/*`, `!.ez/lib` and `.ez/lib/*`, which `ez init`
writes. git cannot re-include a file under a directory it has excluded, so
under a bare `.ez/` no allowlist line works, and ez replaces that line with
the three.

## Check, build and run

- `ez check` checks the entry without running it.
- `ez build [out]` builds the entry to a native binary.
- `ez run [args..]` checks and runs the entry with bend, as `cargo run` runs a
  binary. The program reads ez's stdin and prints straight to the terminal as
  it goes, gets every word after `run`, and its status is the status of the
  command. The entry is the one `ez.toml` names, or `main.bend` when it names
  none. The words go to `bend <entry>`, which takes the first `--`
  and refuses a word that starts with `-` before it, so a program's flags go
  after one: `ez run -- --verbose`.

## Tools

The tool commands build and run another project's binary, whether that
project uses ez or is a plain Bend repository:

```
ez tool sync                      build and link every pinned tool, at its lock rev
ez tool run [--entry F] <target> [-- args..]
                                  fetch, build and run a repo's binary, or a
                                  hub package's (name@version)
ez tool install <target> [--entry F]
                                  build the binary and link it on PATH
ez tool upgrade <target> [--entry F]
                                  rebuild when the commit moved, refresh the link
```

A target is read as in [Targets](#targets). `ez tool run <target>` passes
every word after the target to the program, dropping one leading `--`, so
`--entry` goes before the target there, as uvx takes its own options before
the command. ez's own runtime takes a `+RTS … -RTS` bracket before ez sees
it, so options for the program's runtime go after a `--RTS`:
`ez tool run <target> --RTS +RTS --gpu off -RTS` starts the program with
`+RTS --gpu off -RTS`.

```bash
ezx bolt@1.90.0.0 check --RTS +RTS --gpu off -RTS            # a package on the hub
ezx Emerging-Patterns/bolt check --RTS +RTS --gpu off -RTS   # an ez project, built from its lock
ezx ./hello                               # a plain Bend repo: builds main.bend
ezx --entry src/cli.bend ./hello          # another file of the same checkout
```

### Pinned tools

A tool the project uses is a `[tools.*]` pin in the ledger:

```toml
[tools.bolt]
hub = "bolt@1.90.0.0"
```

or, for a program that is not on the hub or a commit that is not released, a
git repository:

```toml
[tools.bolt]
git = "https://github.com/Emerging-Patterns/bolt"
tag = "v0.4.0"
entry = "bolt/main.bend"
```

A tool has no `hash` and is never a dependency. `ez lock` records
what the pin resolves to in the lock: for a hub name, the package and
everything it imports; for a repository, the commit its `tag` or `rev` names
and that checkout's `narHash`. `ez lock --upgrade` moves a `tag` (see
[Lock](#lock) and [Upgrade](#upgrade)). To move a hub name, edit it and run
`ez lock`. `ez tool sync` checks every pin against the lock before
it installs any, then builds and links each at the lock rev. It runs one
install per pin, so a later install that refuses leaves the earlier ones
installed, as `cargo install a b` does.

In a [workspace](#workspaces) the pins are those of every member's ledger and
the root's.

### What a target builds

A target resolves to a commit or to a hub package:

- A name that matches a `[tools.*]` pin resolves to what `ez.lock.toml` has for
  it. If the section was edited since the lock was made, the command stops and
  says to run `ez lock`. For a `git` pin that is the rev, which has to be a full commit. So `ez
  tool run bolt` uses the lock's rev, while `ez tool run owner/repo` is the
  repo's HEAD.
- For a `hub` pin it is the package the lock gives the name. ez builds it from
  the packages `[closures]` lists for that name, fetched from the hub, and asks
  git nothing (`laws/HubToolBuiltFromLock.bend`).
- A hub package's `<name>@<version>` that no pin has is built as if a project
  with nothing else in it pinned it: ez makes the lock `ez lock` would make
  there, and builds from that (`laws/HubNameTargetBuilt.bend`). It needs no
  project. The hub is the one `[package] hub` names in the ez.toml here, or
  bend's own. Your project's lock is not read.
- A remote resolves to `git ls-remote <url> HEAD`.
- A path resolves to a clean `HEAD`. A worktree with uncommitted or untracked
  changes (untracked files count whatever the repository's own settings
  hide), or a path that is not the top of a checkout, has no commit and is
  built every time.

The built file is the pin's `bin`, then the pin's `entry`, then the file
`--entry` names, then the checkout's `bin`, then its `entry`, then
`main.bend`. So `--entry` picks another file of an ez project, as
cargo's `--bin` does, but does not move a pin, which the project decided. A
built file that is not in the checkout is refused before anything is
written, with a message that names it and suggests `--entry`. A hub package
has no `ez.toml`, so for one the file is the pin's `bin`, then its `entry`, then
`--entry`, then `main.bend`.

### Plain Bend repositories

A checkout with no `ez.toml` is a plain Bend repository, and runs the way
`uvx` runs any package. It has no git dependencies and no lock, so ez builds
it with `BEND_LIB` set to a library of its own in the cache, `<slug>/lib`,
beside its binaries, and bend fetches the program's `0x…` and
`<name>@<version>` hub imports into it itself. Those are content-addressed,
so bend checks each against its name. A build that fails because bend could
not load an import says so on stderr, as any failed build does.

A checkout that has an `ez.toml` and no `ez.lock.toml` is an ez project whose
author has not locked it, and is refused with a pointer to `ez lock`.

### The cache

The checkout and the binary are cached under `$XDG_CACHE_HOME/ez/tool/<slug>`,
or `~/.cache/ez/tool/<slug>` when that is unset.

- The slug of a URL or of `owner/repo` drops a trailing `.git`. A URL with no
  host, `file:///srv/repo`, is cached as `file://localhost/srv/repo` is. A
  slug that is empty, absolute, or climbs with `..` is refused.
- A hub package's slug is its hub and its name, `hub.bend-lang.com/bolt@1.90.0.0`,
  and it is kept by its hash where a remote is kept by its commit. The lock ez
  makes for one no pin has is `<slug>/ez.lock.toml`, so the hub is asked about
  a name once. A lock there that is cut short is made again.
- A remote's checkout is kept per commit, under `<slug>/<rev>/src`, and
  reused while its `rev` record names that commit.
- Every binary is kept under `<slug>/bin/<record>/`, named by its `key`: that
  commit, the built file and `bend version`. So a pin's `bin` or
  `entry`, a free run of the same repository at another commit, and a new
  bend each build their own binary, and none rebuilds another's.

### run

`ez tool run` builds the binary and runs it, as `cargo run` does. It says on
stderr what it resolves and builds, and a build that fails shows bend's output
there too. Then the built program reads ez's stdin and prints straight to the
terminal as it goes, and its status is the status of the command.

`ezx <target> [-- args..]` is `ez tool run`. The nix install provides it; to
make one yourself, see the [README](../README.md#install).

### install and upgrade

`ez tool install` fetches the lock, for an ez project, and builds
`<slug>/bin/<record>/<name>.out`, then links that file onto PATH as
`<name>`. Each long step says what it is doing before it waits, and on
success the command names what it installed and where the link is.

`<name>` is the package name in the target's `ez.toml` (`bolt` for bolt), or
`app` when the ledger names none. For a plain repository it is the built
file's name without `.bend` (`cli` for `src/cli.bend`), or the repository's
name, the last segment of its URL or path with `.git` dropped, when that is
`main`. For a hub package it is the name before the `@`. A name that is not a
TOML bare key is refused.

The link goes in the first of these that is set and nonempty:

1. `$EZ_TOOL_BIN/<name>`
2. `$XDG_BIN_HOME/<name>`
3. `~/.local/bin/<name>`

The directory is created when it is missing. With none of the three, install
and upgrade refuse before anything is built.

`ez tool upgrade` reads that commit again, builds it when no binary is kept
for its record, and writes the link again. A binary already built for that
record is left in place. Neither install nor upgrade runs the binary.

A target, ledger, fetch, build or link that fails exits 1, and a command that
refuses writes nothing: no checkout, no binary, no link.

## The hub

Hub packages come from `https://hub.bend-lang.com`, or from the hub a `hub`
key in the ledger's `[package]` table names. The lock records that hub, and
`ez fetch` fetches hub packages from it. `ez lock` does not read `BEND_HUB`.

### Named imports

A hub package can be imported by name, as bend 2.0.26 and later allow:
`import <name>@<version>/file.bend as P`. `ez add` records one:

```bash
ez add bend-tensors@0.0.0.2          # or: ez add bend-tensors@0.0.0.2 lib.bend
```

It asks the hub the ledger names (`[package] hub`) for the hash the name
names, fetches that package, checks its manifest hashes to that name, lays
it under `BEND_LIB` with the name's file beside it, and records a dependency
with `hub = "<name>@<version>"`, its hash and entry in the lock:

```toml
[deps.bend-tensors]
hub = "bend-tensors@0.0.0.2"
```

Then it prints the hash and the line to import it by, `import
bend-tensors@0.0.0.2/tensors.bend as Tensors`. The key is `--rename NAME` when
given, else the key ez.toml already gives that name at any version, so adding
another version replaces it, else the name before the `@`. To keep both, see
"Two versions of one package". A key ez.toml gives any other dependency is
refused, unless `--rename` asks for it. The word after the name is the entry,
since the version is already pinned. With none, the entry is the package's
`main.bend`, else the file its name names (`bend-kit-bytes.bend`, then
`kit-bytes.bend`, then `bytes.bend`), else its first top-level `.bend` file,
where `LAWS.bend` and `PROOF.bend` come last. With no such file none is
recorded and no import line is printed. The entry only picks the import line ez prints,
since the hash covers the whole package, so only the lock records it. A name
the hub does not have, a package that does not hash to it, and an entry the
package lacks are refused, and a refused add writes nothing. You can also write
the section by hand.

`ez lock` pins every name to its hash under `[names]` in ez.lock.toml. It asks
the hub only for a name that neither ez.toml nor the lock already records,
which happens only for names a dependency imports. A named import in your own
files must be in ez.toml, or `ez lock` refuses. `ez lock` and `ez fetch`
write `BEND_LIB/names/<name>@<version>`, the file bend reads a name from, so
bend never asks the hub at build time; `ez fetch` rewrites one that names
another hash and says so. `ez doctor` fails when a names file is missing or
names another hash. A name is a pin, so a plain `ez lock` never moves it:
`ez lock --upgrade` moves it to the newest version, and
`ez add <name>@<version>` to the one you say.

## Publish

`ez publish` sends the entry to the hub with `bend --publish`, under ez's own
`0x` name. Publishing is irreversible and public, so every check that can be
made before the upload is made first:

1. there is a ledger that parses, and it names the entry, and the name it
   publishes under, if any, is one bend takes;
2. `git status --porcelain --untracked-files=normal` names no path, and git
   could answer it;
3. the walk from the entry makes a package;
4. git tracks every file of that package, unchanged (`git ls-files -v` tag
   `H`), so an ignored file is refused too;
5. `ez lock` would leave the lock as it is;
6. every hub package the package imports is on the hub.

The fifth is what `ez doctor` says of the lock, over the whole workspace in a
workspace: checks and builds read the lock, so with a stale one they looked at
other packages than the ones the files import now. It asks no network, and so
needs the locked packages under `BEND_LIB`, which `ez fetch` lays:

```
ez: the lock is not as ez lock would leave it, so what was checked may not be what would be sent. Nothing was sent; run ez lock, or what a line below says:
  ez.lock.toml: out of date with ez.toml and the sources; run ez lock
```

For the last check ez reads the hub imports of the package's files, each
`0x<hash>/...` and each `<name>@<version>/...`, and asks the hub the ledger
names (`[package] hub`) about each, as `ez lock` does: the hub must serve a
manifest that hashes to the `0x` name, and must resolve a name to a `0x` name,
the one `ez.lock.toml`'s `[names]` or ez.toml records for it when either does.
A package on the hub is built from the hub alone, so one that imports a
dependency you vendored from git, or a name the hub does not know, is refused,
as `cargo publish` refuses a dependency that is not on crates.io:

```
ez: the package imports hub packages that https://hub.bend-lang.com does not have, or could not be asked about, and a package on the hub has to build from the hub alone, so nothing was sent:
  0x04b9afdd6d6a56039c5ce6dfb1e55294 (eztoml, git https://github.com/Emerging-Patterns/eztoml) is not on the hub; publish it first
```

Every missing import is named, with the dependency's key and origin when
ez.toml records it. A hub that cannot be reached, or that answers with
anything but the package or a 404, refuses too, since what cannot be checked
is not sent. A package with no hub import asks the hub nothing.

Only then does bend upload. Just before it does, ez prints, on stderr, the
line the hub will describe the package by:

```
hub description: # demo: a demo
```

The hub takes the first line of the package's first file by path, in plain
string order, so an uppercase letter comes before every lowercase one, and
passes over every file named `LICENSE` and the `README.md`. The package's
files are the entry, the files it imports, the `LICENSE` beside each and the
README beside the entry, so the line is the
entry's first line unless a file it imports sorts before it: an entry
`main.bend` importing `lib/util.bend` is described by the first line of
`lib/util.bend`. The line comes as bend starts, not as a question: to change
it, stop bend while it mines its proof of work, edit the file, commit, and
publish again. A publish refused before the upload prints only why.

bend cannot report a package's hash without
uploading it, so its answer is checked after: ez succeeds only when bend exits
0, a line of its output is exactly a `0x` name, and every such line equals
ez's own hash. It then prints that hash and the import line for the entry's
path inside the package. Any other answer exits 1, with no import line.

`bend --publish` reads the hub from `BEND_HUB` itself, while ez checks the
imports against the hub the ledger names. Both are
`https://hub.bend-lang.com` unless you set one, so a project that publishes to
another hub names it in both places.

### Publishing by name

A package can also go on the hub under a name, so that others import it as
`<name>@<version>` (see [Named imports](#named-imports)). Give the ledger's
`[package]` table `publish-as`, and a version:

```toml
[package]
name = "tensors"
entry = "tensors.bend"
publish-as = "bend-tensors"
version = "1.2.0"
```

`ez publish` then runs `bend tensors.bend --publish bend-tensors@1.2.0.0`,
which publishes the package and names it in one run, and on success prints
the hash and `import bend-tensors@1.2.0.0/tensors.bend as Tensors`. bend asks
you to `bend login` the first time, and the hub refuses a name that is
someone else's or a version that does not go up.

The version can be left out of ez.toml and said when publishing, for a project
whose version is already written elsewhere, such as in a release tag:

```
ez publish --version 1.2.0
```

- `publish-as` is a hub name, as bend's rule reads one: a lowercase letter,
  then a-z, 0-9 and `-`, 1 to 64 characters in all. Whether you may take a
  name is the hub's to decide. It is not `name`, which
  is the ledger's own and may be anything, and not `hub`, which is the hub's
  URL.
- `version` is `MAJOR.MINOR.PATCH`, three numbers with no leading zeros.
  bend's versions have four numbers, so ez publishes `1.2.0` as `1.2.0.0`. A
  pre-release or build suffix, such as `1.2.0-rc.1` or `1.2.0+abc`, is
  refused: the hub has no way to write one.
- With `publish-as` and no `version`, `ez publish` needs `--version`, and
  without it refuses, naming both ways to give one. It does not publish such a
  package by hash.
- `--version` beside a `version` in ez.toml must be the same one; another is
  refused, naming both. `--version` with no `publish-as` is refused.
- With `version` and no `publish-as`, or with either one or `--version`
  malformed, `ez publish` refuses.
- All of these exit 1 before ez asks git anything or runs bend.
- With neither key, it publishes by hash as above.

## Tree

`ez tree` shows what the project depends on, as `cargo tree` does: the
dependencies ez.toml names, and under each package the packages its own
`.bend` files import. The tools ez.toml pins come after, under `[tools]`.

```text
ezhttp
├── bend-kit-bytes@0.3.2.0
│   └── 0x4eed9d7ac6ece61523d747a9d804e4f0
├── bend-kit-dns@0.6.0.2
│   ├── bend-kit-bytes@0.3.2.0 (*)
│   └── bend-kit-wire@0.4.6.1
├── bend-kit-wire@0.4.9.0
└── ezjson@1.5.0.0
[tools]
└── bolt@1.90.0.0
    ├── ezjson@1.5.0.0
    └── shake@0.9.0.0
(*) what it imports is listed above
```

Here two versions of bend-kit-wire are locked, and the tree shows which
package brings in the older one. `ez doctor` lists every package that is there
at more than one version: see "Two versions of one package" above.

- A package goes by its name on the hub, or by its name in ez.toml and its
  repo or its member's path, or by its repo alone, or by its hash when
  nothing names it.
- A package marked `(*)` has a line above with what it imports under it.
- The tree is of `ez.lock.toml` as it stands. Whether the lock is up to date
  is what `ez doctor` says. A dependency the lock does not hold, such as one
  no source imports, is marked `(not in ez.lock.toml)`.
- A tool from a git repo has one line: it is locked in its own repo.
- When a locked package is not under `BEND_LIB`, `ez tree` runs `ez fetch`
  first, and it writes nothing else. When one is still not there, it refuses
  with exit 1 and prints no tree.

## Doctor

`ez doctor` reports on the toolchain and the project, and never writes to
your source. It reports:

- which `ez` is reporting, as `ez --version` prints it, and the versions of
  `bend`, the C compiler (`$CC` when it is set, else `cc`) and `git`;
- the ledger: the package, its entry and how many dependencies it names;
- what the lock names, and whether every locked package is under `BEND_LIB`;
- whether the lock is up to date: it runs a plain `ez lock` without the
  network, over the ledger, the committed sources and the trees under
  `BEND_LIB`, and compares the text with `ez.lock.toml` byte for byte, as
  `cargo --locked` and `uv lock --check` do. A lock that is stale, one
  `ez lock` would refuse to write, or one it cannot judge because a package
  is missing from `BEND_LIB`, fails the command;
- drift: every hash an import line names that the ledger does not, and every
  ledger dependency no import line names. It never rewrites your
  source to fix it;
- each package the project holds at more than one version, with what imports
  each. This is a note and no problem: see "Two versions of one package"
  above.

It exits 1 when it reports any problem, after reporting everything it found.

## Workspaces

A repository that holds several packages can share one lock across them, as
a uv or cargo workspace does. Give the root ledger a `[workspace]` table:

```toml
[package]
name = "app"
entry = "main.bend"
[workspace]
members = ["cli", "libs/*"]
exclude = ["libs/scratch"]
```

- Each member is a directory with its own committed ez.toml. An entry in
  `members` is a path from the root, or `<dir>/*`, which names every
  directory directly under `<dir>` that holds a committed ez.toml. `exclude`
  takes plain paths. No other glob is read.
- The root is a member too when its ledger has a `[package]` table. A root
  with none only holds the workspace and the lock.
- An entry with an empty, `.`, `..` or misplaced `*` segment, a plain path
  with no committed ez.toml, a member with its own `[workspace]` table, and
  two members with one `[package] name` are refused.

Run in a directory, ez takes as its root the nearest directory at or above
it, up to the top of the git checkout, whose `[workspace]` names it as a
member. With none, the directory is a project of its own, as before.

When the root's `[workspace]` can't be read, every command in the workspace
says why and writes nothing. That holds for a `members` that is no list of
strings, a shared dependency that is no section, and an entry that names no
directory, such as `libs/**` or `./libs/a`. A directory the table still
plainly leaves out is not stopped. When the root's ez.toml does not parse at
all and declares a workspace, ez can't tell who its members are, so every
command below it refuses.

From any member:

| Command | Acts on |
| :-- | :-- |
| `ez lock`, `ez lock --upgrade` | every member's ledger; writes one `ez.lock.toml` at the root |
| `ez fetch` | the root's lock, into the root's `.ez/lib` |
| `ez tree` | every member's dependencies and tools, and the root's lock |
| `ez doctor` | every member, and the root's lock |
| `ez add`, `ez remove` | the member's own ledger, then the root's `ez.lock.toml` |
| `ez check`, `ez build`, `ez run` | the member's own entry, with `BEND_LIB` at the root's `.ez/lib` |
| `ez publish` | the member's own package, judged against the root's lock, which has to be current |
| `ez tool run`, `install`, `upgrade`, `sync` | the pins of the root's ledger and every member's, and the root's lock |

The tool commands read every pin of the workspace from its root or any
member, so `ez tool run <name>` finds a tool whichever ledger pins it, and
`ez tool sync` links the same tools from each. The program runs in the
directory you gave the command in, and a relative path target is read from
there. Two pins of the name asked about that differ, or for `sync` of any
name, are refused, naming both ledgers, and a pin edited since the lock was
made is refused, naming its ledger. A target that no ledger pins works as it
does in a project of its own, except that the hub for `name@version` is the
one the root's ledger names (`laws/WorkspaceToolPins.bend`).

The lock is planned from every member's ledger joined: the root's
`[package]`, then every dependency and tool of the root and each member. Two
declarations of one name that differ, a member naming another hub than the
root's, and one git source pinned at two commits or tags are refused, naming
both. `ez add` in a member, of a source the workspace
already pins, takes that pin when you give no ref.

With another ref, or another version of a hub package, `ez add` moves the
dependency everywhere in the workspace: every member that records it, and the
root, takes the new pin under the key it already uses, and every import line
under the root that names the old one names the new one. A member that does
not record it is left alone, and so is a nested ez.toml that is not a member.
A member that others import by its `0x` hash gets a new hash when its imports
change, and the lines that name it are rewritten too. ez says which ledgers it
moved:

```text
ezsys: moved in libs/b/ez.toml too
ezsys: imports now name ezsys@0.2.0.0
```

`ez add` and `ez remove` in a member, or at the root, write the ledger they
act on and then the root's lock, as a plain `ez lock` at the root would
write it, in one plan, and never a lock in the member. When that
lock refuses, they write nothing. A ledger written at the root keeps its
`[workspace]` table.

### Sharing a dependency's version

The root can say once which version of a dependency the whole workspace
takes. Write it in a `[workspace.deps.<name>]` section of the root's
ez.toml, and have each package that uses it say `workspace = true` under the
same name:

```toml
# ez.toml at the root
[workspace]
members = ["libs/*"]

[workspace.deps]

[workspace.deps.ezjson]
hub = "ezjson@1.15.0.0"
```

```toml
# libs/a/ez.toml
[deps.ezjson]
workspace = true
```

`ez add` writes both for you. Run it with `--workspace` in the package that
takes the dependency, or at the root:

```sh
ez add ezjson --workspace
ez add ezjson@1.15.0.0 --workspace
ez add owner/repo v2 --workspace
```

The shared section is written in the root's ez.toml, under the name `ez add`
records the dependency by (`--rename` picks another), and every package that
has a section of that name then says `workspace = true`. The package the
command runs in gets one too. At a root with no `[package]`, nothing but the
shared section is added. Outside a workspace `--workspace` is refused and
nothing is written.

Once a name is shared, `ez add <name>` in another package takes it: the
package gets `workspace = true` and the version stays the shared one, with no
look for a newer release. `ez add <name> --workspace` of a name that is shared
already does the same: it takes the shared version and doesn't ask for a newer
one.

A shared section is written as any `[deps.<name>]` section is, from the hub
or from a git repository; a relative repository path is read from the root.
The import lines name the version as usual, and ez.lock.toml is the one the
same workspace would have with the section written out in each package.

The version then moves in one place:

| You run | What happens |
| :-- | :-- |
| `ez add <name>` in a package | the package takes the shared entry as it is |
| `ez add <name>@<version>`, or a git ref, in the root or a package | the shared entry takes it, and every import line under the root is rewritten |
| `ez remove <name>` in a package | the package's section goes; so does the shared entry when no other package takes it |
| `ez remove <name>` at a root with no section of that name | the shared entry goes when no package takes it, and is refused, naming them, while one does |
| `ez lock --upgrade`, with or without `--package <name>` | the shared entry takes the newest pin, and the packages' sections stay as they are |
| `ez lock`, `ez doctor`, `ez tree`, `ez publish` | read each such section as the shared entry |

- A package that writes out another version under a shared name is refused,
  naming both versions. The same version written out is fine. To keep a
  second version, give it its own name (`ez add ... --rename <name>`).
- A shared name that is also a member's `[package] name` is refused.
- A shared name is letters, digits, `-` and `_`, and each shared dependency
  is a section of its own: a quoted name, or `ezjson = "..."` under
  `[workspace.deps]`, is refused.
- `workspace = true` under a name that is neither shared nor a member is
  refused.
- A shared entry that no package takes is left out of the lock, and `ez
  doctor` says so. `ez lock --upgrade` does not move it.
- A second version that a library brings in itself is not affected.
- Tools have no shared table.

### Depending on a member

A member depends on another with a section that names it by its
`[package] name` and says nothing else:

```toml
[deps.parse]
workspace = true
```

It records no hash and no source: the member's hash is the walk of its
committed files from its entry, which `ez lock` works out each time and
records in the lock as `kind = "member"`, laying the walked tree under
`BEND_LIB/<hash>`. The walk takes along what `ez add` and `ez publish` take:
every `LICENSE` beside a file of the package, the `README.md` beside the
entry, and the foreign bodies. So the hash is the one a program outside the
workspace gets when it adds the member from the repository
(`laws/MemberWalkedAsAdded.bend`). A section that names no member or shared
dependency, names its own member, or gives a hash, an entry or a source is
refused.

How you import a member depends on whether it has a published name, as for a
package from outside:

- A member whose ledger gives `publish-as` and `version` is imported by the
  name `ez publish` would give it, `import parse@1.2.0.0/lib.bend as Parse`,
  with or without a section. `ez lock` resolves the name to the member's
  hash, records it under `[names]`, and never asks the hub or the old lock
  about it. Edit the member and run `ez lock`, and the name moves to the new
  hash with no source rewritten. The import is the same once the
  member is published. Raising `version`, or changing `publish-as`, leaves
  the import lines on the old name: a plain `ez lock` refuses, and `ez lock
  --upgrade --package <name>`, with the member's `[package] name`, moves
  them in every member and at the root, as `ez lock --upgrade` does. A line on
  any older version of the member's `publish-as` that no ledger records moves
  too, so a branch from before a release can be merged and upgraded. `ez add`
  and `ez remove` refuse while such a line is there. That
  upgrade also moves lines that import the member by its hash to the name,
  which is what to run once after a member first gets a `publish-as` and a
  `version`. A version that a ledger records as a dependency of its own, to
  keep a published one beside the member, stays where it is. Files committed
  under `.ez/` are packages' and are left alone.
- Someone else's package on the hub may have the name a member publishes
  under. To import one, record it under a name of its own (`ez add
  <name>@<version> --rename <other>`): that version stays. An import of a
  version that no ledger records moves to the member.
- A member with neither, or with `publish-as` and no `version`, is imported by
  its `0x` hash. Editing it moves its
  hash and leaves the import lines naming the old one, so a plain `ez lock`
  refuses, naming the file, the member and `ez lock --upgrade --package
  <name>`, and writes nothing. That upgrade rewrites the lines, and carries
  on to every member imported by hash whose files it rewrote, until no line
  names an old hash. An upgrade that moves a dependency such a member imports
  moves the member too, and does the same with the lines that name it, in one
  run, with `--package <dependency>` as well.

  That takes the lock that records the old hash. With no record of it, `ez
  lock` asks the hub for the hash, and when the hub has no such package it
  also names the members that have every file imported under it, each with
  its hash now. A member whose own package holds the importing file is not
  among them. Write the one you meant on the import line and run `ez lock`.

`ez fetch` lays a member from the committed tree, and only when its walk
hashes to what the lock records; a member edited since the lock was written
is refused by name and nothing is laid. The `LICENSE` and the `README.md`
count as files of the member here, so a lock from an ez that left them out
(1.53.0 and before) is written again once: with `ez lock`, or with `ez lock
--upgrade --package <name>` when files import the member by its hash. `ez doctor` gives each
member its own drift report, its import lines against its own ledger, judges
the root lock over every member's ledger, and reports a member whose files
walk to another hash than the lock records. In nix,
`ez.bendLib ./ez.lock.toml` lays a member's files from the workspace the
lock sits in, each checked against its sum.

A program outside the workspace adds a member by its name, `ez add acme/web
--package parse` (see [A package of a
repository](#a-package-of-a-repository)). To release a member on its own, tag
the commit `parse-v1.2.0`.

`ez init` under a workspace root makes a project of its own and does not add
it to `members`, and a member cannot be a `[tools.*]` pin.

## Nix

In a flake, `lib.${system}` builds the program the ledger names and turns
`ez.lock.toml` into a `BEND_LIB` store path, so there is nothing to copy into
your repo:

```nix
inputs.ez.url = "github:Emerging-Patterns/ez";

# ...
ez = inputs.ez.lib.${system};

pkg = ez.mkPackage { inherit bend; src = self; };

checks.${system}.proofs = ez.mkProofs {
  ez = inputs.ez.packages.${system}.default;
  src = self;
  name = "…-proofs";
};
lint = ez.mkLint { src = self; };
docs = ez.mkDocCheck { src = self; };
```

- `mkPackage` builds `bin` from `ez.toml` when that is set, otherwise
  `entry`, otherwise `main.bend`, and wraps the binary with `bend` on `PATH`.
  - `lock` is an explicit lock path.
  - `bendLib`, when set, is the store path used as `BEND_LIB` and wins over
    that lock.
  - With neither, `BEND_LIB` comes from `src/ez.lock.toml` when that file is
    present.
- `ez.bendLib ./ez.lock.toml` is that tree on its own. Every file comes from a
  fixed-output derivation keyed by the sha256 the lock already records, so
  the build needs no network and `bend` never reaches the hub.
  Every name in the lock's `[names]` table is laid as `ez fetch` lays it,
  `names/<name>@<version>` holding the hash and a newline, so a dependency
  that imports another package by its hub name builds too.
- `mkProofs` runs `ez prove` over a copy of `src`. This repo's own `proofs`
  check is that.
- `mkLint` builds `bolt` from `[tools.bolt]` in the lock and runs `bolt
  check` over a copy of `src`, or bare `bolt` when the pin's tag or hub
  version is a bolt before 1.65.0, whose bare `bolt` linted (`ez.lintArgs
  pin` is that choice). `args` overrides the words after `bolt`; with an
  explicit `bolt` they default to `check`.
- `mkDocCheck` checks the Bend code in `README.md` and `docs/`; see [Code in the
  docs](#code-in-the-docs).
- `toolPackage` builds one locked tool, from its commit or from its hub
  packages, and `devPackages src` builds every
  one.
- `mkShell` puts those on `PATH` when `src` is set.

None of these need `inputs.bolt`.

This repo's `fresh` check (`mkFresh`) is a clone with no network:
`sh bootstrap.sh` over that tree fetches nothing, the build in the README
builds, and `ez lock` with `ez.lock.toml` deleted writes it back byte for
byte. CI also follows the README's install steps without nix and runs
`ez prove`.

### Code in the docs

`mkDocCheck` runs `bend --check-only` on every code block tagged `bend`, each
as a program of its own, and names the line of the document an error is on. It
looks in `README.md` and `docs/`, or in `paths`, a list of files and
directories. Nothing is run, and there is no network: a block may import
what `ez.lock.toml` locks.

An import of the package itself, `import acme-json@1.4.0.0/main.bend`, is read
from the tree being checked, whatever the version. So a release pull request
passes with a version the hub does not have yet, and `X.Y.Z.0` can stand for
"the one you have". The package's hub name is `publish-as` in `ez.toml`, or
`name` without one.

[doccmd](https://github.com/adamtheturtle/doccmd) finds the blocks, and its
comments say what a block needs that a reader does not. They do not show on
the rendered page:

````markdown
<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import acme-json@X.Y.Z.0/main.bend as Json
-->

```bend
def one() -> String:
  Json.print(Json.num("1"))
```

<!--- invisible-code-block: bend
law one_is_1:
  {one() == "1" : String}
def one_is_1():
  {==}
-->

<!--- group doccmd[all]: end -->
````

- The blocks between `group` comments are one program, so a later block can use
  what an earlier one imports and defines.
- An `invisible-code-block` holds what the page leaves out. A law there keeps a
  result the page states true.
- `<!--- skip doccmd[all]: next -->` leaves out the block after it, for one
  that is a sketch and not a program.

A block that reaches an effect or an `@unsafe` def passes when it type-checks,
unless that is how it proves a law. A fence with no tag is not looked at, and
the check fails when it finds no block at all.

## Prove and test

### prove

`ez prove` is the gate. It runs `bend` on every `PROOF.bend` in the tree, all
at once, and passes a proof only when the first line bend prints is exactly
`ALL PROOFS CHECK`, the verdict bend 2.0.32 and later print for a file with no
main. A proof that reaches an `@unsafe` def or foreign code, imports included,
is `SOME PROOFS FAIL`, so a PROOF.bend imports only modules that run nothing.
ez keeps the half of a module that runs programs or fetches over the network
in a sibling module no law imports (`src/git/exec.bend` beside `src/git/git.bend`, for
one). The gate reads the line rather than the exit status.

It prints a line for each proof and then the count, and exits 1 when any
proof failed. Nothing is cached, so every run checks every proof.

### test

`ez test` runs every `*/tests/*.bend`, each as its own `bend`, all at once,
and holds each run's output to the `#|` trailer at the end of its file.

This repo's tests are the end-to-end tests under `tests/`, which drive real
git daemons, `bend --publish` and `nix-build`, so CI does not run them.

### Limits

These variables apply to both `ez prove` and `ez test`:

- `EZ_CAP` sets the memory cap each `bend` runs under.
- `EZ_JOBS` sets how many run at once. It defaults to your cores, and never
  to more of them than the memory cap divides the machine into, since any one
  `bend` may claim the whole cap.
- `EZ_DEADLINE` is `ez test`'s budget in seconds, or `0` for no budget. The
  default is five minutes for a whole run, and a run that takes longer fails
  on that the way a test that printed the wrong line fails.
