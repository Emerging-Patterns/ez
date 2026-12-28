# Design: ez.toml asks, ez.lock.toml pins

## Draft Status

State: Accepted, and all four stages have landed. The maintainer chose the split below over keeping `rev` in ez.toml.

### Decided questions

- [x] `hash`, `narHash`, `root` and the commit a tag resolved to move to the lock, as uv and cargo keep them. We recommended leaving `rev` in ez.toml, so that ez.toml alone names exact bytes. The maintainer preferred the shorter ledger, knowing that a deleted lock then resolves its tags again. The name a git dependency is imported by survives that: `ez lock` takes it from the committed import lines (`laws/LostNameReadFromImports.bend`).
- [x] An `entry` is written only when a person chose one. Otherwise the package's own is used.
- [x] The laws change with the model. We considered trimming ez.toml only as it is written and planning over the full ledger as before, which would have left most proofs alone, and decided against it: the model would then say a dependency always has a hash, and the file would say it does not.

---

## Summary

Before this change ez.toml recorded both what a person asked for and what ez resolved it to. A dependency added as `snap@1.6.0.0` was written with that name, its `0x` hash and the entry file ez picked, and a git dependency with its url, tag, commit, root and NAR hash. The lock repeated most of it.

Now ez.toml holds the ask and the lock holds the pin:

```toml
# ez.toml
[deps.snap]
hub = "snap@1.6.0.0"

[deps.ezjson]
git = "https://github.com/Emerging-Patterns/ezjson"
tag = "v1.5.0"

[deps.sha256]
git = "https://github.com/noah-emp/bend-sha256"
rev = "f6c04a400b83cb927ea76b939d9351ef426e370d"
entry = "package.bend"
```

```toml
# ez.lock.toml, beside its other tables
[deps.snap]
hash = "0x868383407d284eb98ec06d42345da047"
hub = "snap@1.6.0.0"
entry = "main.bend"
```

The lock already worked this way for tools: `[tools.<name>]` there is the ledger's pin, filled in. `[deps.<name>]` is the same table for dependencies.

## What each section may say

| Ask | Keys in ez.toml | Pinned in the lock |
| :-- | :-- | :-- |
| a hub package by name | `hub` | `hash`, `entry` |
| a hub package by hash | `hash`, `entry` | the same |
| a git tag | `git`, `tag` | `hash`, `rev`, `root`, `narHash`, `entry` |
| a git commit | `git`, `rev` | `hash`, `root`, `narHash`, `entry` |
| a workspace member | `workspace = true` | nothing: it is the committed tree |
| a tool | `git`, `tag` or `rev` | `rev`, `root`, `narHash`, `entry` or `bin` |

A git ask or a tool may also give `entry`, and a tool `bin`, when a person chose the file. A hub package asked for by its hash alone keeps both keys, since `ez lock` has no name to ask the hub for it by. `vendor = true` stays in ez.toml: it says what to commit, and nothing resolves it. A hub package needs no `entry` in ez.toml even when one was given to `ez add`, because its hash covers the whole package and the entry only picks the import line ez prints.

## Reading a ledger

Every command that needs a pin reads ez.toml together with the lock. A dependency's pin is, in this order:

1. its own section, when that section still holds everything a pin has. This is every ez.toml written before this change, so an old project reads as it always did;
2. the lock's `[deps.<name>]`, when it answers the same ask: the same `hub` name, or the same git url with the same `tag`, or the same `rev` when there is no tag, and the same `entry` when the ask gives one;
3. nothing. The ask is **open**.

A record that answers another ask is never used. So editing `tag` in ez.toml opens that one ask and leaves every other pin alone.

In a workspace the lock is the root's. A member's relative git url is compared as the member's own directory reads it, seen from the root, which is how the joint ledger already anchors it. So `../dep` and `../../libs/dep` in `libs/a` are the same ask.

Two sections of one name are answered by one record, so reading back what a lock wrote is only guaranteed for a ledger that gives each name once.

## Open asks

`ez lock` resolves an open ask the way `ez add` would resolve it from the command line, and writes the pin to the lock. It moves no pin that is not open, so "a plain lock moves no pin" still holds, and it still writes nothing but the lock. When a listed file imports the old hash of an ask that was edited by hand, the lock refuses as it does now for any hash the ledger does not name, and says to put the old ref back and move the dependency with `ez add`, which rewrites the imports. `ez add` could move it straight from the edited section, by the hash the lock still holds under that name. That is not done.

`ez check`, `ez build` and `ez run` read only `[package]`, so an open ask does not stop them. Every other command that needs the pin refuses, naming the ask and `ez lock`. That includes `ez add`, `ez remove` and `ez lock --upgrade`: each works from pins, so an open ask is locked first.

**Update (editing without a lock):** `ez add` and `ez remove` no longer refuse an open ask. They resolve it as `ez lock` does and then do their own work on the ledger that gives, and write every pin to the lock in the same step (`laws/EditResolvesOpenAsks.bend`). Sending a person to `ez lock` first was a dead end when a file imported a package ez.toml did not record yet: `ez lock` stops there and says to run `ez add`. In a workspace the open asks are the joint ledger's, so an open ask in one member does not stop an add in another. An ask that cannot be resolved still stops the command, with the reason `ez lock` gives, so a section naming a package the hub does not have is taken out of ez.toml by hand.

**Update (which file is a hub package's own):** the hub does not say which file a package is imported by, and ez took `main.bend`, else the first `.bend` file by name. Of the 280 named packages on the hub on 2026-12-25, 159 have several files and no `main.bend`, and for many the first file was `LAWS.bend`, or a helper such as `pure.bend`. ez now looks for the file named like the package before that, whole and then without each leading word, so `ez add bend-kit-bytes@0.4.0.0` prints an import of `bytes.bend` and no longer of `array-proof.bend`. 92 of the 159 have such a file. For the rest it takes the first file that is not `LAWS.bend` or `PROOF.bend`, which is still a guess (`laws/HubEntryNamedLikePackage.bend`). An `entry` a lock already records stays as it is.

**Update (how a hub pin moves):** `ez add <name>@<version>` moves a hub dependency and the import lines that name it, but nothing a person tries first said so. `ez lock --upgrade --package <name>` said `pinned by its hash` and exited 0, and the guide said to edit the version in ez.toml and run `ez lock`, which refuses, since the sources still import the old version; its only suggestions went back to the old version, and `ez add` of the new one refuses too, because it moves imports from the version ez.toml records. The upgrade now names the pin and the add that moves it, the refusal says how to go to the version ez.toml has, and the guide says to use the add. What each command does is unchanged.

A git section with neither a tag nor a commit asks for nothing in particular, and is refused. uv and cargo take the default branch there. We refuse because `ez add` already picks one and writes down which, and ez.toml would otherwise not say what the project follows.

With no lock every ask but an old full section is open. A hub name resolves to what it did before, and so does a commit, unless the package was pinned under an older hash rule (see [Known gaps](#known-gaps)). A tag resolves to the commit it names now, which is the cost the maintainer accepted.

## Writing

`ez add`, `ez remove` and `ez lock --upgrade` write ez.toml as asks, every section of it, so the first of them run in an old project trims it. They write the lock in the same plan already (`laws/AddRemoveRelock.bend`), so the pins they drop from ez.toml are in the lock that lands with it.

An old section's `entry` does not say whether a person chose it. A hub section's is dropped, because the hash covers the whole package. A git section's is kept, as if a person had, and stays until they delete it or run `ez add` again without one. Comparing it with the package's own entry at the next checkout, as this design first said, is not done.

## The model

The planners work over the ledger with its pins, `M.Manifest`, as they did before. Two pure functions stand between it and the files. `Book.read` (`src/lock/book.bend`) gives it from ez.toml's text and the lock's pins, or the first open ask. `Asks.ledger` (`src/lock/asks.bend`) gives what ez.toml says for it. We had planned one type for an ask and another for a pin, and kept `M.Dep` for both: an ask is a dependency with the resolved fields empty.

The guarantee that carries the change is the round trip: the asks and the pins a command writes read back to the pinned ledger it planned.

## Laws

New:

- `AskReadsWithItsPin`: a section reads as the lock's record of the same ask, and never as a record of another.
- `OldLedgerReadsAlone`: a ledger whose sections are all full reads as it did, whatever the lock holds.
- `LockPinsReadBack`: the lock made from a ledger reads back, beside the same ez.toml, as that ledger.
- `RootLockAnswersMembers`: a member's ask is answered by the pin the root's lock holds for it, from the member's own directory.
- `WrittenLedgerIsAsks`: ez.toml as a command writes it says what was asked for and nothing that was resolved.
- `OpenAskResolved`: a plain lock resolves the open asks and no other.
- `LockRecordsItsPins`: the lock holds one `[deps.<name>]` for every dependency the ledger names, imported or not, and a workspace member none.

Reworded:

- `WrittenLedgerReadsBack` is over the two files together: with the lock written beside it, that ez.toml reads back to the ledger the command planned.
- `PlainLockKeepsLedger` and `LockReproducible`: the lock is a function of the asks, the pins that answer them, and the committed tree.
- `MissingHashReportedFirst`: a section with no hash is an open ask, not a ledger that does not parse.
- `NarlessToolPinRefused` and `RevlessToolPinRefused`: a tool pin with no commit or NAR hash is open, and a plain lock fills it.

## Rollout

Each stage is released before the next is used in another repository, since an older ez cannot read a trimmed ez.toml: it stops at "has no hash".

| Stage | What lands |
| :-- | :-- |
| P1 | The lock records `[deps.*]`. Nothing reads them yet. |
| P2 | Every command reads ez.toml with its lock, so a trimmed ledger works everywhere its asks are answered. Nothing writes a trimmed one. |
| P3 | `ez lock` resolves open asks, dependencies' and tools'. |
| P4 | `ez add`, `ez remove` and `ez lock --upgrade` write asks, and `docs/formats.md` and the guide say so. Anything else that reads a hash or a commit out of ez.toml has to read the lock instead. |

After P1 an older lock is out of date, since it has no `[deps.*]`, so `ez doctor` asks for one `ez lock` in each project.

## Known gaps

- A git package pinned before bend 2.0.40 has a hash that leaves out its README, and one from before 2.0.27 its `LICENSE` files too. The lock keeps that hash. When the lock is gone, `ez lock` resolves the commit to the hash of today's rule, and the import lines still name the old one, so the lock takes that from the hub or refuses. `ez lock` could try the older rules too and take the one the committed sources import. ez's own `sha256` is such a pin.
- `ez lock --upgrade` walks a git package from the entry the lock recorded, even when the package's own `[package] entry` has changed since and nobody chose one. `ez add` picks up the new one.
- A git section that gives a `hash` counts as holding its own pin, so one with a `hash` and no `rev` stops the lock with git's own message. `ez lock` could take the hash as something the resolved package has to match, as it takes a given `root` or `narHash`.
