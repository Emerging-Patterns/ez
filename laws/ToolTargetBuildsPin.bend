# A target naming a `[tools.*]` pin in ez.toml builds the lock's rev, url,
# entry and bin; one the lock pins by a hub name builds the package that name
# names (laws/HubToolBuiltFromLock.bend). A hub package's `<name>@<version>`
# that no pin has is built as if one did (laws/HubNameTargetBuilt.bend). An
# `owner/repo` or URL target builds the commit `git ls-remote <url> HEAD`
# names. A path builds its clean `HEAD`. A checkout with no ez.toml is a plain
# Bend repository: it is built with no lock fetched and with BEND_LIB at a
# library of its own under the cache, where bend fetches its hub imports. A
# checkout with an ez.toml and no ez.lock.toml is refused when its binary is
# to be built.
import Base
import ../src/ledger/manifest.bend as M
import ../src/lock/book.bend as Book
import ../src/toml/toml.bend as T
import ../src/git/git.bend as Git
import ../src/lock/up.bend as Up
import ../src/ez/target.bend as Tgt
import ../src/tool/world.bend as TW
import ../src/tool/plan.bend as TP

# ---------------------------------------------------------------------------
# laws/ToolTargetBuildsPin.bend: what a target builds

# LAW: a name the project's ledger pins, that the lock pins in a git repo as
# the ledger asks for it (laws/EditedToolPinRefused.bend), is the pin the lock
# records under it, `ss` being the lock's tables
law tool_pin_src:
  for +w: TW.World
  for +m: M.Manifest
  for +ss: List<&2, T.Sect>
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for named: {TP.unpinned(m, TW.target(w)) == False{} : Bool}
  for lock: {TW.lock(w) == Some{ss} : Maybe<&2, List<&2, T.Sect>>}
  for pinned: {String.is_empty(M.tool.name(TP.pin.in(ss, TW.target(w)))) == False{} : Bool}
  for held: {Book.tool.held("", M.tool.find(TP.tools.of(m), TW.target(w)), TP.pin.in(ss, TW.target(w)))
    == True{} : Bool}
  for git: {M.source.is_git(M.tool.source(TP.pin.in(ss, TW.target(w)))) == True{} : Bool}
  {TP.src(w) == TP.Pin{TW.target(w),
    M.source.url(M.tool.source(TP.pin.in(ss, TW.target(w)))),
    M.source.rev(M.tool.source(TP.pin.in(ss, TW.target(w)))),
    TP.over.of(M.tool.bin(TP.pin.in(ss, TW.target(w))),
      M.tool.entry(TP.pin.in(ss, TW.target(w))))} : TP.Src}

# LAW: those tables are what the project's ez.lock.toml says, from the first
# question to the last
law tool_lock_is_the_file:
  for act: TW.Act
  for target: String
  for want: String
  for here: String
  for env: TW.Env
  for bend: String
  for ledger: Maybe<&2, String>
  for body: String
  for rs: List<&2, TW.Reply>
  for us: List<&2, Up.Reply>
  {TW.lock(TW.more(TW.start(act, target, want, here, env, bend, ledger, Some{body}), rs, us))
    == Some{T.sects(T.parse(body))} : Maybe<&2, List<&2, T.Sect>>}

# LAW: and the ledger is what its ez.toml says, read with that lock
law tool_ledger_is_the_file:
  for act: TW.Act
  for target: String
  for want: String
  for here: String
  for env: TW.Env
  for bend: String
  for ledger: Maybe<&2, String>
  for lock: Maybe<&2, String>
  for rs: List<&2, TW.Reply>
  for us: List<&2, Up.Reply>
  {TW.project(TW.more(TW.start(act, target, want, here, env, bend, ledger, lock), rs, us))
    == TW.project.of(Book.of.files(ledger, "", lock)) : M.Read}

# LAW: and is built at the lock's rev
law tool_pin_rev:
  for +w: TW.World
  for +n: String
  for +u: String
  for +r: String
  for +o: String
  for s: {TP.src(w) == TP.Pin{n, u, r, o} : TP.Src}
  {TP.rev(w) == r : String}

# LAW: from the lock's url
law tool_pin_url:
  for +w: TW.World
  for +n: String
  for +u: String
  for +r: String
  for +o: String
  for s: {TP.src(w) == TP.Pin{n, u, r, o} : TP.Src}
  {TP.place(w) == TP.place.pin(Tgt.classify(u)) : Tgt.Place}

# LAW: with the file the lock's `bin` or `entry` names
law tool_pin_over:
  for +w: TW.World
  for +n: String
  for +u: String
  for +r: String
  for +o: String
  for s: {TP.src(w) == TP.Pin{n, u, r, o} : TP.Src}
  {TP.over(w) == o : String}

# LAW: a plain repository is built with no lock fetched
law tool_plain_no_lock:
  for +w: TW.World
  for ok: {TP.refuses(w) == False{} : Bool}
  for miss: {TP.reuse(w) == False{} : Bool}
  for p: {TP.plain(w) == True{} : Bool}
  {TP.fetches(TP.plan(w)) == False{} : Bool}

# LAW: with BEND_LIB at a library of its own under the cache, beside its
# binaries, for bend to fetch its hub imports into
law tool_plain_lib:
  for +w: TW.World
  for ok: {TP.refuses(w) == False{} : Bool}
  for miss: {TP.reuse(w) == False{} : Bool}
  for p: {TP.plain(w) == True{} : Bool}
  {TP.built.lib(TP.plan(w)) == TP.dir(w) ++ "/lib" : String}

# LAW: while an ez project whose checkout has no ez.lock.toml is refused
# when its binary is to be built
law tool_ledger_needs_lock:
  for +w: TW.World
  for miss: {TP.reuse(w) == False{} : Bool}
  for p: {TP.plain(w) == False{} : Bool}
  for none: {TP.co.lock(TP.co(w)) == None{} : Maybe<&2, String>}
  {TP.refuses(w) == True{} : Bool}

# LAW: any other word is a free target, where its word names
law tool_free_src:
  for +w: TW.World
  for +m: M.Manifest
  for led: {TW.project(w) == M.Good{m} : M.Read}
  for free: {TP.unpinned(m, TW.target(w)) == True{} : Bool}
  {TP.src(w) == TP.Free{Tgt.classify(TW.target(w))} : TP.Src}

# LAW: a free remote is built at the commit its HEAD names
law tool_free_rev:
  for +w: TW.World
  for +url: String
  for +slug: String
  for +text: String
  for s: {TP.src(w) == TP.Free{Tgt.Remote{url, slug}} : TP.Src}
  for said: {TP.head.said(w, url) == Up.Said{text} : Up.Said}
  {TP.rev(w) == Git.tip.rev(Git.rows(String.lines(text))) : String}

# LAW: a path is built at the commit git says of it
law tool_path_rev:
  for +w: TW.World
  for +p: String
  for +abs: String
  for +top: String
  for +head: String
  for ok: Bool
  for +status: String
  for s: {TP.src(w) == TP.Free{Tgt.Local{p}} : TP.Src}
  for l: {TP.loc(p, w) == TP.Loc{abs, top, head, ok, status} : TP.Loc}
  {TP.rev(w) == TP.local.rev(abs, top, head, ok, status) : String}

# LAW: which is its HEAD when it is the top of a clean checkout
law local_rev_clean:
  for +abs: String
  for +head: String
  {TP.local.rev(abs, abs, head, True{}, "") == head : String}
