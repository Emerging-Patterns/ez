# ez.toml and ez.lock.toml

This page defines the two files ez keeps in a project: what each key means,
and what a tool that rewrites them must keep. It describes lock version 2.
The [guide](guide.md) says which command writes what; [LAWS.bend](../LAWS.bend)
holds the guarantees.

## The two files

| File | Written by | Holds |
| :--- | :--- | :--- |
| `ez.toml`, the ledger | a person, `ez init`, `ez add`, `ez remove`, `ez lock --upgrade` | the package, and what it asks for: its direct dependencies and tools, by version, tag or commit |
| `ez.lock.toml`, the lock | `ez lock`, and the commands that lock after editing the ledger | what each of those asks resolved to, every package of the closure with its source and files, and the names it resolved |

This is how uv and cargo split the two: ez.toml says what was asked for, and the
lock says what it resolved to. A tool that needs a dependency's hash or commit
reads the lock.

Plain `ez lock` never writes ez.toml and moves no pin. It resolves a
section that neither file holds a pin for, and writes that pin to the lock.

## Hashes

- **File digest.** The lowercase hex SHA-256 of a file's bytes, 64
  characters. This is the digest `bend --publish` and the hub name a file by.
  A lock an older ez wrote may hold a digest of each character's low eight
  bits instead; on ASCII files the two are the same, and a reader may accept
  either.
- **Package hash** (`0x` hash). `0x` followed by the first 32 hex characters
  of the SHA-256 of the package's manifest text. The manifest is one line per
  file of the package, `<digest> <path>\n`, sorted by path. The package's
  files are the import closure of its entry, plus every file named exactly
  `LICENSE` beside one of them, as `bend --publish` takes them. A package hash matches `0x[0-9a-f]{32}`.
- **narHash.** The SRI SHA-256 of a git checkout in NAR serialization, with
  the top-level `.git` removed and without submodules, as `nix hash path
  --sri` reports it (`sha256-…`).
- **Name.** A hub `<name>@<version>`, matching
  `[a-z][a-z0-9-]{0,63}@N.N.N.N` where each `N` is a decimal with no leading
  zero. A name the hub has answered names the same hash forever.

## The TOML ez reads and writes

Both files are a subset of TOML that eztoml reads and writes:

- Every value is a basic string with no `"`, no `\` and no control character
  but a tab (U+0000 to U+001F, and U+007F, so no newline), except the booleans
  `vendor` and `workspace`, written bare, and `[workspace]` `members` and
  `exclude`, which are arrays of such strings. ez refuses to write a value that
  breaks this, and writes nothing.
- A value you write by hand can hold one all the same, in a literal string
  (`'a"b'`) or as an escape (`"\\"`, `"\r"`). Every command that reads
  ez.toml refuses such a value in a key ez reads, or in `[workspace]` `members`
  or `exclude`, and says which key it is.
- A key with an empty value is not written. An absent key and an empty one
  mean the same thing.
- Paths use `/` on every system.
- ez writes the parent tables (`[deps]`, `[tools]`, `[packages]`) as empty
  headers. A reader must not depend on them.

ez reads a ledger into its own model of the file, which holds no comment and no
key this page does not define. Writing an ez.toml that is there, it changes only
what that model changed (see [Rewriting these files](#rewriting-these-files)).

## ez.toml

```toml
[package]
name = "myapp"
entry = "src/main.bend"

[deps.sha256]
git = "https://github.com/you/bend-sha256"
rev = "f6c04a400b83cb927ea76b939d9351ef426e370d"
entry = "package.bend"

[deps.json]
hub = "emerging-ezjson@1.2.0.0"

[tools.bolt]
hub = "bolt@1.90.0.0"
```

### `[package]`

| Key | Meaning |
| :--- | :--- |
| `name` | the package's name |
| `entry` | the file the package's imports start from; `main.bend` when absent |
| `bin` | the file `ez build`, `ez run` and the tool commands build; the entry when absent |
| `hub` | the hub the packages come from; `https://hub.bend-lang.com` when absent |
| `publish-as` | the hub name `ez publish` names the package by; absent publishes it by hash alone |
| `version` | the version `ez publish` names it with; with `publish-as` alone, `ez publish --version` says it, and members import the package by hash |

A root ledger with no `[package]` table is a virtual workspace root.

### `[workspace]`

| Key | Meaning |
| :--- | :--- |
| `members` | directories relative to the root, each a path or `<dir>/*` for every directory directly under `<dir>` |
| `exclude` | directories taken back out |
| `deps` | a table of dependencies the workspace shares |

A member's own ez.toml must not have a `[workspace]` table.

Each `[workspace.deps.<name>]` section is a shared dependency. It is written
as a `[deps.<name>]` section is, from a hub package or a git repository, and
a relative repository path in it is read from the root. A ledger of the
workspace takes it with `[deps.<name>]` saying `workspace = true` and nothing
else. Its `<name>` is letters, digits, `-` and `_`. A name that needs quotes,
and a key under `deps` that is no section, are refused, and nothing is written.

```toml
[workspace]
members = ["libs/*"]

[workspace.deps]

[workspace.deps.ezjson]
hub = "ezjson@1.15.0.0"
```

The lock records a shared dependency as it records any other: its
`[deps.<name>]` is what it would be had every one of those sections written
the entry out. An older ez does not read the table, and refuses to lock such
a workspace, writing nothing.

### `[deps.<name>]`

`<name>` is the dependency's name in this project, a TOML bare key. Import
lines never use it: they use the hash, or the `hub` name. The sections list
the packages this project imports directly. The rest of the closure is the
lock's job.

`[deps]` and `[tools]` hold sections and nothing else. A key with a value of its
own there, as `ezjson = "ezjson@1.14.0.0"` or an inline table, a table that only
holds tables, and a `deps` or `tools` that is no table are refused, naming the
key and the section to write, and nothing is written.

A section says what was asked for, and ez.lock.toml's `[deps.<name>]` says what
it resolved to: the hash, the commit, the root, the NAR hash and the entry. A
reader that needs one of those takes it from the lock's section of the same
name, which answers the ask when it has the same `hub` name, or the same `git`
and `tag`, and agrees with whatever else the section gives. When the lock has no
answer, `ez lock` resolves the section and writes one.

There are three kinds of source.

**Hub.** No `git` key and no `workspace` key.

| Key | Meaning |
| :--- | :--- |
| `hub` | the `<name>@<version>` the dependency was added by, when it was added by name. It is the name the project's import lines use. Not a bare name. |
| `hash`, `entry` | the package's `0x` hash and entry, written only when there is no `hub` name to ask for it by |

**Git.** A `git` key. For a package the hub never published, or one pinned
to a commit.

| Key | Meaning |
| :--- | :--- |
| `git` | the repository URL, or a local path as it was given |
| `tag` | the tag that was asked for, which `ez lock --upgrade` re-resolves; absent for a commit pin |
| `rev` | the full commit, when there is no `tag` |
| `entry` | the file the package starts from, when a person chose one, on `ez add`'s command line or here, or when the package is in a directory of its repository; without it, the entry of the package at the top |
| `vendor` | `true` when the package is committed under `.ez/lib` |

**The workspace says which.** `workspace = true`, and no `hash` and no other
source key. The section's name is either a dependency the workspace shares
(`[workspace.deps.<name>]`, see above) or a member's `[package] name`, whose
package is the member's committed tree.

**A section that holds its own pin.** An older ez wrote every key of the pin
into ez.toml: `hash`, `entry`, and a git section's `rev`, `root` and
`narHash`. A section with a `hash` still reads as its own pin, whatever the lock
says (`laws/OldLedgerReadsAlone.bend`). The next `ez add`, `ez remove` or
upgrade that moves a pin writes the whole file as asks, dropping what the lock
holds. It keeps a git section's `entry`, since the file does not say who chose
it.

### `[tools.<name>]`

A pinned CLI. It is not a dependency: it has no `hash`, and the project's own
files do not import it. It is pinned by one of:

| Key | Meaning |
| :--- | :--- |
| `hub` | the `<name>@<version>` of a program published on the hub |
| `git` | the repository, with `tag` or `rev`, as a git dependency has |

and it may name the file to build:

| Key | Meaning |
| :--- | :--- |
| `entry` | the file to build, when the tool's own ledger should not decide |
| `bin` | the binary file to build, likewise |

For a `hub` tool, `ez lock` resolves the name to a hash and records the package
and everything it imports (`laws/HubToolLocked.bend`). For a `git` tool it
resolves the commit and the NAR hash. A tool that names only `git` is filled by
`ez lock --upgrade`. A section with both keys is a `git` tool.

## ez.lock.toml

```toml
[lock]
version = "2"
hub = "https://hub.bend-lang.com"

[packages."0x3bdc0c9f5265bb49f7fc76b61f529f24".source]
kind = "git"
url = "https://github.com/you/bend-sha256"
rev = "f6c04a400b83cb927ea76b939d9351ef426e370d"
entry = "package.bend"
root = "."
narHash = "sha256-Tu8uurWltf6TQd0mNO10BTQq5WYPKrLhOAa+GZRp/zY="

[packages."0x3bdc0c9f5265bb49f7fc76b61f529f24".files]
"core.bend" = "bece2919b7a164b125bce89c0b893448067971ef3f754febd519c47408b94706"
"package.bend" = "e9b20f06fd38bda4647198d28e1c18cbbe092bb60b79db134bb705efb6fc9da7"

[names]
"bolt@1.90.0.0" = "0x…"
"emerging-ezjson@1.2.0.0" = "0x…"

[closures]
"bolt@1.90.0.0" = "0x… 0x… 0x…"

[deps.sha256]
hash = "0x3bdc0c9f5265bb49f7fc76b61f529f24"
git = "https://github.com/you/bend-sha256"
rev = "f6c04a400b83cb927ea76b939d9351ef426e370d"
root = "."
narHash = "sha256-Tu8uurWltf6TQd0mNO10BTQq5WYPKrLhOAa+GZRp/zY="
entry = "package.bend"

[deps.ezjson]
hash = "0x…"
hub = "emerging-ezjson@1.2.0.0"
entry = "main.bend"

[tools.bolt]
hub = "bolt@1.90.0.0"
```

The tables come in this order: `[lock]`, the packages in hash order, `[names]`,
`[closures]`, then the dependencies and the tools, each in ledger order. Each
package's files are in path order. The
text depends only on what was resolved, not on the order it was found in, and a fresh clone locks to the same bytes.

### `[lock]`

| Key | Meaning |
| :--- | :--- |
| `version` | `"2"` |
| `hub` | the hub the packages were resolved against, and the base URL of a hub file: `<hub>/<hash>/<path>` |

A lock an older ez wrote may hold a bend version here. Nothing reads it.

### `[packages."<hash>".source]`

One per package of the closure, direct or not, keyed by its `0x` hash.

| `kind` | Other keys |
| :--- | :--- |
| `hub` | none |
| `git` | `url`, `rev`, `entry`, `root`, `narHash`, and `tag` when one was asked for |
| `member` | `path`, the member's directory from the workspace root, and `entry` |

`url` is the ledger's `git`, and `tag` the ledger's. `rev` is the full commit,
`root` the directory inside the checkout the package's paths are written from
(`.` for the top), and `narHash` the checkout's narHash, which nix fetches it
by.

### `[packages."<hash>".files]`

Every file of the package, as `"<path>" = "<digest>"`, the
path relative to the package's root. A reader rebuilds the manifest from this
table and checks it against the hash.

### `[names]`

Every `<name>@<version>` the lock resolved, with the `0x` hash it names, in
name order. Absent when nothing was imported by name. `ez fetch` lays each
one as `BEND_LIB/names/<name>@<version>`, holding the hash and a newline.

### `[closures]`

One line for each tool pinned by its hub name: the `<name>@<version>`, and the
hash of its package and of every package that one imports, directly or not, in
order with a space between them. Absent when no tool is pinned by a hub name.
A tool is built with these packages and no others of the project's
(`laws/HubToolBuiltFromLock.bend`), so every project that pins it builds the
same program.

### `[deps.<name>]`

What the ledger's `[deps.<name>]` resolved to: its `hash`, its `entry`, and its
`hub` name or its `git`, `rev`, `tag`, `root` and `narHash`. This is where a
dependency's hash and commit are recorded, and ez.toml does not repeat them.
Every dependency of the ledger has one, whether or not a file imports it yet
(`laws/LockRecordsItsPins.bend`). So does a package that came along with a git
dependency of its repository (`laws/MembersComeAlong.bend`): it is under its
hash, `[deps.0x…]`, with the keys of a git dependency, and ez.toml has no
section for it. A workspace member has none, since its
package is the committed tree, and `vendor` is not repeated here. In a
workspace these are the dependencies of every member, a relative `git` path
written from the root.

A lock an older ez wrote has no such tables, so `ez doctor` calls it out of
date. One `ez lock` adds them and changes nothing else.

### `[tools.<name>]`

The ledger's `[tools.<name>]` pin, filled in. A `git` tool has its `git`, `tag`,
`entry` and `bin`, with the `rev`, `root` and `narHash` it resolved to. A `hub`
tool has its `hub`, `entry` and `bin`; its hash is in `[names]` and its packages
in `[closures]`.

## Rewriting these files

A tool that writes ez.toml keeps:

- **Every key of every section it finds**, keys and tables this page does not
  define among them. A section may still hold its own pin, and dropping one key
  of it changes what it asks for.
- **`tag`.** `ez lock --upgrade` re-resolves it. A dependency with no `tag`
  is a commit pin, and its `rev` is what it asks for.
- **`entry`.** It is there because a person chose the file, or the package.
- **`vendor`.** The `.gitignore` allowlist is made from it.
- **`hub` as `<name>@<version>`.**
- **`[deps]` as direct dependencies only.**
- **`[tools.*]` and `[workspace]`.**

This is how ez keeps them. A section that ez has no reason to change stands byte
for byte, and so does a table ez does not write. In a section that changes, a key
ez has no reason to change, or does not write, stands byte for byte, and a key
whose value changes keeps the rest of its line. A section that goes, as
`ez remove` takes a dependency's, goes with its keys. Where a file is laid out so
that this cannot be done, as with a dotted key (`snap.hub = "..."`), ez writes the
file anew and says that its comments, and the keys ez does not write, are lost.

ez.lock.toml is ez's output. Another tool may read it. A tool that writes it
must write text `ez lock` would write from the same ledger, or `ez lock` will
rewrite it.
