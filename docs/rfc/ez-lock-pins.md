# Design: ez.toml asks, ez.lock.toml pins

## Draft Status

State: Accepted. P1, P2 and P3 have landed; P4 is not implemented. The maintainer chose the split below over keeping `rev` in ez.toml.

### Decided questions

- [x] `hash`, `narHash`, `root` and the commit a tag resolved to move to the lock, as uv and cargo keep them. We recommended leaving `rev` in ez.toml, so that ez.toml alone names exact bytes. The maintainer preferred the shorter ledger, knowing that a deleted lock then resolves its tags again.
- [x] An `entry` is written only when a person chose one. Otherwise the package's own is used.
- [x] The laws change with the model. We considered trimming ez.toml only as it is written and planning over the full ledger as before, which would have left most proofs alone, and decided against it: the model would then say a dependency always has a hash, and the file would say it does not.

---

## Summary

ez.toml today records both what a person asked for and what ez resolved it to. A dependency added as `snap@1.6.0.0` is written with that name, its `0x` hash and the entry file ez picked, and a git dependency with its url, tag, commit, root and NAR hash. The lock repeats most of it.

After this change ez.toml holds the ask and the lock holds the pin:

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
# ez.lock.toml, beside the tables it has now
[deps.snap]
hash = "0x868383407d284eb98ec06d42345da047"
hub = "snap@1.6.0.0"
entry = "main.bend"
```

The lock already works this way for tools: `[tools.<name>]` there is the ledger's pin, filled in. `[deps.<name>]` is the same table for dependencies.

## What each section may say

| Ask | Keys in ez.toml | Pinned in the lock |
| :-- | :-- | :-- |
| a hub package by name | `hub` | `hash`, `entry` |
| a hub package by hash | `hash` | `entry` |
| a git tag | `git`, `tag` | `hash`, `rev`, `root`, `narHash`, `entry` |
| a git commit | `git`, `rev` | `hash`, `root`, `narHash`, `entry` |
| a workspace member | `workspace = true` | nothing: it is the committed tree |
| a tool | `git`, `tag` or `rev` | `rev`, `root`, `narHash`, `entry` or `bin` |

A git ask or a tool may also give `entry`, and a tool `bin`, when a person chose the file. `vendor = true` stays in ez.toml: it says what to commit, and nothing resolves it. A hub package needs no `entry` in ez.toml even when one was given to `ez add`, because its hash covers the whole package and the entry only picks the import line ez prints.

## Reading a ledger

Every command that needs a pin reads ez.toml together with the lock. A dependency's pin is, in this order:

1. its own section, when that section still holds everything a pin has. This is every ez.toml written before this change, so an old project reads as it always did;
2. the lock's `[deps.<name>]`, when it answers the same ask: the same `hub` name, or the same git url with the same `tag`, or the same `rev` when there is no tag, and the same `entry` when the ask gives one;
3. nothing. The ask is **open**.

A record that answers another ask is never used. So editing `tag` in ez.toml opens that one ask and leaves every other pin alone.

In a workspace the lock is the root's. A member's relative git url is compared as the member's own directory reads it, seen from the root, which is how the joint ledger already anchors it. So `../dep` and `../../libs/dep` in `libs/a` are the same ask.

Two sections of one name are answered by one record, so reading back what a lock wrote is only guaranteed for a ledger that gives each name once.

## Open asks

`ez lock` resolves an open ask the way `ez add` would resolve it from the command line, and writes the pin to the lock. It moves no pin that is not open, so "a plain lock moves no pin" still holds, and it still writes nothing but the lock. When a listed file imports the old hash of an ask that was edited by hand, the lock refuses as it does now for any hash the ledger does not name, and says to put the old ref back and move the dependency with `ez add`, which rewrites the imports. P4 lets `ez add` move it from there, by the hash the lock still holds under that name.

`ez check`, `ez build` and `ez run` read only `[package]`, so an open ask does not stop them. Every other command that needs the pin refuses, naming the ask and `ez lock`. That includes `ez add`, `ez remove` and `ez lock --upgrade`: each works from pins, so an open ask is locked first.

A git section with neither a tag nor a commit asks for nothing in particular, and is refused. uv and cargo take the default branch there. We refuse because `ez add` already picks one and writes down which, and ez.toml would otherwise not say what the project follows.

With no lock every ask but an old full section is open. A hub name and a commit resolve to what they did before. A tag resolves to the commit it names now, which is the cost the maintainer accepted.

## Writing

`ez add`, `ez remove` and `ez lock --upgrade` write ez.toml as asks, every section of it, so the first of them run in an old project trims it. They write the lock in the same plan already (`laws/AddRemoveRelock.bend`), so the pins they drop from ez.toml are in the lock that lands with it.

An old section's `entry` does not say whether a person chose it. A hub section's is dropped. A git section's is kept until ez next checks the package out and can compare it with the package's own.

## The model

`M.Dep` stops standing for both. Two types take its place:

- an **ask**: a name and what was asked for, in one of the forms above. ez.toml is a list of these, and parsing and rendering it is between text and asks.
- a **pin**: a name, a hash, an entry and a resolved source, which is what `M.Dep` holds today. The lock's `[deps.*]` tables are a list of these.

A function from asks and pins gives the pinned ledger the planners work over, or the first open ask. The guarantee that carries the change is the round trip: the asks and the pins a command writes read back to the pinned ledger it planned.

## Laws

New:

- `AskReadsWithItsPin`: a section reads as the lock's record of the same ask, and never as a record of another.
- `OldLedgerReadsAlone`: a ledger whose sections are all full reads as it did, whatever the lock holds.
- `LockPinsReadBack`: the lock made from a ledger reads back, beside the same ez.toml, as that ledger.
- `RootLockAnswersMembers`: a member's ask is answered by the pin the root's lock holds for it, from the member's own directory.
- `WrittenLedgerIsAsks`: ez.toml as a command writes it holds no pin, and with the lock written beside it reads back to the ledger the command planned.
- `OpenAskResolved`: a plain lock resolves the open asks and no other.
- `LockRecordsItsPins`: the lock holds one `[deps.<name>]` for every dependency the ledger names, imported or not, and a workspace member none.

Reworded:

- `WrittenLedgerReadsBack` is over the two files together.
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
| P4 | `ez add`, `ez remove` and `ez lock --upgrade` write asks. `docs/formats.md` and the guide say so, and the fleet's own readers of ez.toml read the lock instead. |

After P1 an older lock is out of date, since it has no `[deps.*]`, so `ez doctor` asks for one `ez lock` in each project.
