# a package's texts that import no package change nothing a lock reads of the
# answers: the same hashes are queued, the same names are open, and the same
# lock is decided
import Base
import ../../src/check/str.bend as Str
import ../../src/lock/world.bend as W
import ../../src/lock/lock.bend as L
import ../../src/lock/up.bend as Up
import ../../src/lock/plan.bend as P
import ../../src/ledger/manifest.bend as M
import ../../src/pkg/pkg.bend as K
import ../../src/check/eq.bend as Eq

# ---------------------------------------------------------------------------
# imports that name no package

# LAW: imports that name no package name none by hash
law none_hashed:
  for hs: List<&2, String>
  for ns: Bool
  for e: {Bool.and(List.is_empty(&2, String, hs), ns) == True{} : Bool}
  {hs == [] : List<&2, String>}

def none_hashed(hs, _ns, e):
  match hs:
    case []:
      {==}
    case h <> t:
      Eq.bit.absurd(&2, {h <> t == [] : List<&2, String>}, e)

# LAW: and none by name
law none_named:
  for hs: Bool
  for ns: List<&2, String>
  for e: {Bool.and(hs, List.is_empty(&2, String, ns)) == True{} : Bool}
  {ns == [] : List<&2, String>}

def none_named(hs, ns, e):
  match hs:
    case False{}:
      Eq.bit.absurd(&2, {ns == [] : List<&2, String>}, e)
    case True{}:
      match ns:
        case []:
          {==}
        case h <> t:
          Eq.bit.absurd(&2, {h <> t == [] : List<&2, String>}, e)

# ---------------------------------------------------------------------------
# what the texts import

# LAW: the packages two lists of imports name by hash are those of each
law specs_append:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  {L.specs(List.append(&2, String, xs, ys)) == List.append(&2, String, L.specs(xs), L.specs(ys))
    : List<&2, String>}

def specs_append(xs, ys):
  match xs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(List<&2, String>,
        List.append(&2, String, List.append(&2, String, L.spec.put(h), L.specs(t)), L.specs(ys)),
        List.append(&2, String, L.spec.put(h), List.append(&2, String, L.specs(t), L.specs(ys))),
        Str.list_append_assoc(String, L.spec.put(h), L.specs(t), L.specs(ys)))
        : {L.specs(h <> List.append(&2, String, t, ys)) == _ : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, rest => List.append(&2, String, L.spec.put(h), rest),
        L.specs(List.append(&2, String, t, ys)), List.append(&2, String, L.specs(t), L.specs(ys)),
        specs_append(t, ys))

# LAW: and so are the names
law named_append:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  {L.named(List.append(&2, String, xs, ys)) == List.append(&2, String, L.named(xs), L.named(ys))
    : List<&2, String>}

def named_append(xs, ys):
  match xs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(List<&2, String>,
        List.append(&2, String, List.append(&2, String, L.named.put(h), L.named(t)), L.named(ys)),
        List.append(&2, String, L.named.put(h), List.append(&2, String, L.named(t), L.named(ys))),
        Str.list_append_assoc(String, L.named.put(h), L.named(t), L.named(ys)))
        : {L.named(h <> List.append(&2, String, t, ys)) == _ : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, rest => List.append(&2, String, L.named.put(h), rest),
        L.named(List.append(&2, String, t, ys)), List.append(&2, String, L.named(t), L.named(ys)),
        named_append(t, ys))

# LAW: a text left out or kept leaves the hashes as they were
law put_specs:
  for gone: Bool
  for +text: String
  for +kept: List<&2, String>
  for +rest: List<&2, String>
  for e: {P.unpacked(K.header(text)) == gone : Bool}
  for er: {L.specs(L.imports(kept)) == L.specs(L.imports(rest)) : List<&2, String>}
  {L.specs(L.imports(P.importer.put(gone, text, kept)))
    == L.specs(List.append(&2, String, K.header(text), L.imports(rest))) : List<&2, String>}

def put_specs(gone, text, kept, rest, e, er):
  match gone:
    case True{}:
      %Equal.sym(List<&2, String>, L.specs(List.append(&2, String, K.header(text), L.imports(rest))),
        List.append(&2, String, L.specs(K.header(text)), L.specs(L.imports(rest))),
        specs_append(K.header(text), L.imports(rest)))
        : {L.specs(L.imports(kept)) == _ : List<&2, String>}
      %Equal.sym(List<&2, String>, L.specs(K.header(text)), [],
        none_hashed(L.specs(K.header(text)), List.is_empty(&2, String, L.named(K.header(text))), e))
        : {L.specs(L.imports(kept)) == List.append(&2, String, _, L.specs(L.imports(rest))) : List<&2, String>}
      er
    case False{}:
      %Equal.sym(List<&2, String>, L.specs(List.append(&2, String, K.header(text), L.imports(rest))),
        List.append(&2, String, L.specs(K.header(text)), L.specs(L.imports(rest))),
        specs_append(K.header(text), L.imports(rest)))
        : {L.specs(L.imports(text <> kept)) == _ : List<&2, String>}
      %er
        : {L.specs(L.imports(text <> kept)) == List.append(&2, String, L.specs(K.header(text)), _) : List<&2, String>}
      specs_append(K.header(text), L.imports(kept))

# LAW: and the names
law put_named:
  for gone: Bool
  for +text: String
  for +kept: List<&2, String>
  for +rest: List<&2, String>
  for e: {P.unpacked(K.header(text)) == gone : Bool}
  for er: {L.named(L.imports(kept)) == L.named(L.imports(rest)) : List<&2, String>}
  {L.named(L.imports(P.importer.put(gone, text, kept)))
    == L.named(List.append(&2, String, K.header(text), L.imports(rest))) : List<&2, String>}

def put_named(gone, text, kept, rest, e, er):
  match gone:
    case True{}:
      %Equal.sym(List<&2, String>, L.named(List.append(&2, String, K.header(text), L.imports(rest))),
        List.append(&2, String, L.named(K.header(text)), L.named(L.imports(rest))),
        named_append(K.header(text), L.imports(rest)))
        : {L.named(L.imports(kept)) == _ : List<&2, String>}
      %Equal.sym(List<&2, String>, L.named(K.header(text)), [],
        none_named(List.is_empty(&2, String, L.specs(K.header(text))), L.named(K.header(text)), e))
        : {L.named(L.imports(kept)) == List.append(&2, String, _, L.named(L.imports(rest))) : List<&2, String>}
      er
    case False{}:
      %Equal.sym(List<&2, String>, L.named(List.append(&2, String, K.header(text), L.imports(rest))),
        List.append(&2, String, L.named(K.header(text)), L.named(L.imports(rest))),
        named_append(K.header(text), L.imports(rest)))
        : {L.named(L.imports(text <> kept)) == _ : List<&2, String>}
      %er
        : {L.named(L.imports(text <> kept)) == List.append(&2, String, L.named(K.header(text)), _) : List<&2, String>}
      named_append(K.header(text), L.imports(kept))

# LAW: the texts that import a package name every hash the package imports
law importers_specs:
  for ss: List<&2, String>
  {L.specs(L.imports(P.importers(ss))) == L.specs(L.imports(ss)) : List<&2, String>}

def importers_specs(ss):
  match ss:
    case []:
      {==}
    case +h <> +t:
      put_specs(P.unpacked(K.header(h)), h, P.importers(t), t, {==}, importers_specs(t))

# LAW: and every name
law importers_named:
  for ss: List<&2, String>
  {L.named(L.imports(P.importers(ss))) == L.named(L.imports(ss)) : List<&2, String>}

def importers_named(ss):
  match ss:
    case []:
      {==}
    case +h <> +t:
      put_named(P.unpacked(K.header(h)), h, P.importers(t), t, {==}, importers_named(t))

# LAW: so they queue the hashes the whole package does
law importers_kids:
  for +ns: List<&2, L.Name>
  for +ss: List<&2, String>
  {L.kids.in(ns, P.importers(ss)) == L.kids.in(ns, ss) : List<&2, String>}

def importers_kids(ns, ss):
  %importers_specs(ss)
    : {L.kids.in(ns, P.importers(ss)) == List.append(&2, String, _, L.name.hashes(ns, L.named(L.imports(ss))))
      : List<&2, String>}
  %importers_named(ss)
    : {L.kids.in(ns, P.importers(ss))
      == List.append(&2, String, L.specs(L.imports(P.importers(ss))), L.name.hashes(ns, _)) : List<&2, String>}
  {==}

# LAW: and as many
law importers_fuel:
  for +ss: List<&2, String>
  {P.fuel.imports(L.imports(P.importers(ss))) == P.fuel.imports(L.imports(ss)) : Nat}

def importers_fuel(ss):
  %importers_specs(ss)
    : {P.fuel.imports(L.imports(P.importers(ss)))
      == Nat.add(List.length(&2, String, _), List.length(&2, String, L.named(L.imports(ss)))) : Nat}
  %importers_named(ss)
    : {P.fuel.imports(L.imports(P.importers(ss)))
      == Nat.add(List.length(&2, String, L.specs(L.imports(P.importers(ss)))), List.length(&2, String, _)) : Nat}
  {==}

# ---------------------------------------------------------------------------
# looking an answer up

# what is found among the lean answers
def found.lean(found: P.Look) -> P.Look:
  match found:
    case P.Absent{}:
      P.Absent{}
    case P.Found{v}:
      P.Found{P.lean.verdict(v)}

law at_lean:
  for hit: Bool
  for +v: W.Verdict
  for +rest: P.Look
  {P.look.at(hit, P.lean.verdict(v), found.lean(rest)) == found.lean(P.look.at(hit, v, rest)) : P.Look}

def at_lean(hit, _v, _rest):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: what is found is the lean answer
law look_lean:
  for js: List<&2, W.Judged>
  for +hash: String
  {P.look(P.lean(js), hash) == found.lean(P.look(js, hash)) : P.Look}

def look_lean(js, hash):
  match js:
    case []:
      {==}
    case W.Judged{+h, +v} <> +t:
      %Equal.sym(P.Look, P.look(P.lean(t), hash), found.lean(P.look(t, hash)), look_lean(t, hash))
        : {P.look.at(String.eq(h, hash), P.lean.verdict(v), _)
          == found.lean(P.look.at(String.eq(h, hash), v, P.look(t, hash))) : P.Look}
      at_lean(String.eq(h, hash), v, P.look(t, hash))

# LAW: a name is answered for or not alike
law absent_lean:
  for found: P.Look
  {P.is.absent(found.lean(found)) == P.is.absent(found) : Bool}

def absent_lean(found):
  match found:
    case P.Absent{}:
      {==}
    case P.Found{_v}:
      {==}

law absent_same:
  for +js: List<&2, W.Judged>
  for +nv: String
  {P.is.absent(P.look(P.lean(js), nv)) == P.is.absent(P.look(js, nv)) : Bool}

def absent_same(js, nv):
  %Equal.sym(P.Look, P.look(P.lean(js), nv), found.lean(P.look(js, nv)), look_lean(js, nv))
    : {P.is.absent(_) == P.is.absent(P.look(js, nv)) : Bool}
  absent_lean(P.look(js, nv))

# ---------------------------------------------------------------------------
# the walk

# LAW: the answers resolve the same names
law names_lean:
  for js: List<&2, W.Judged>
  {W.names.of(P.lean(js)) == W.names.of(js) : List<&2, L.Name>}

def names_lean(js):
  match js:
    case []:
      {==}
    case W.Judged{_h, v} <> +t:
      match v:
        case W.Ok{_fs, _ss}:
          names_lean(t)
        case W.No{_why}:
          names_lean(t)
        case W.Named{+ns}:
          Equal.cong(List<&2, L.Name>, List<&2, L.Name>, rest => List.append(&2, L.Name, ns, rest),
            W.names.of(P.lean(t)), W.names.of(t), names_lean(t))

# LAW: so the table is the same
law table_lean:
  for +led: M.Read
  for +js: List<&2, W.Judged>
  {P.table(led, P.lean(js)) == P.table(led, js) : List<&2, L.Name>}

def table_lean(led, js):
  Equal.cong(List<&2, L.Name>, List<&2, L.Name>, ns => List.append(&2, L.Name, L.ledger.names(led), ns),
    W.names.of(P.lean(js)), W.names.of(js), names_lean(js))

# LAW: one package queues the same
law step_look_lean:
  for found: P.Look
  for +ns: List<&2, L.Name>
  for +src: L.Src
  for +hash: String
  for +rest: List<&2, String>
  for +packs: List<&2, L.Pack>
  for +asks: List<&2, String>
  for +bad: String
  {P.step.look(found.lean(found), ns, src, hash, rest, packs, asks, bad)
    == P.step.look(found, ns, src, hash, rest, packs, asks, bad) : P.Walk}

def step_look_lean(found, ns, src, hash, rest, packs, asks, bad):
  match found:
    case P.Absent{}:
      {==}
    case P.Found{v}:
      match v:
        case W.No{_why}:
          {==}
        case W.Named{_names}:
          {==}
        case W.Ok{+fs, +ss}:
          Equal.cong(List<&2, String>, P.Walk,
            hs => P.Walk{List.append(&2, String, rest, hs), L.Pack{hash, src, fs} <> packs, asks, bad},
            L.kids.in(ns, P.importers(ss)), L.kids.in(ns, ss), importers_kids(ns, ss))

law step_pick_lean:
  for seen: Bool
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +hash: String
  for wk: P.Walk
  {P.step.pick(seen, orgs, ns, P.lean(js), hash, wk) == P.step.pick(seen, orgs, ns, js, hash, wk) : P.Walk}

def step_pick_lean(seen, orgs, ns, js, hash, wk):
  match seen:
    case True{}:
      {==}
    case False{}:
      match wk:
        case P.Walk{+rest, +packs, +asks, +bad}:
          %Equal.sym(P.Look, P.look(P.lean(js), hash), found.lean(P.look(js, hash)), look_lean(js, hash))
            : {P.step.look(_, ns, L.origin(orgs, hash), hash, rest, packs, asks, bad)
              == P.step.look(P.look(js, hash), ns, L.origin(orgs, hash), hash, rest, packs, asks, bad) : P.Walk}
          step_look_lean(P.look(js, hash), ns, L.origin(orgs, hash), hash, rest, packs, asks, bad)

# LAW: one step of the walk is the same
law walk_step_lean:
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for wk: P.Walk
  {P.walk.step(orgs, ns, P.lean(js), wk) == P.walk.step(orgs, ns, js, wk) : P.Walk}

def walk_step_lean(orgs, ns, js, wk):
  match wk:
    case P.Walk{queue, +packs, +asks, +bad}:
      match queue:
        case []:
          {==}
        case +h <> +t:
          step_pick_lean(Bool.or(L.has(packs, h), L.seen.holds(asks, h)), orgs, ns, js, h,
            P.Walk{t, packs, asks, bad})

law walk_more_lean:
  for done: Bool
  for +fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  for ih: {P.walk(fuel, orgs, ns, P.lean(js), P.walk.step(orgs, ns, js, wk))
    == P.walk(fuel, orgs, ns, js, P.walk.step(orgs, ns, js, wk)) : P.Walk}
  {P.walk.more(done, wk, now => P.walk(fuel, orgs, ns, P.lean(js), P.walk.step(orgs, ns, P.lean(js), now)))
    == P.walk.more(done, wk, now => P.walk(fuel, orgs, ns, js, P.walk.step(orgs, ns, js, now))) : P.Walk}

def walk_more_lean(done, fuel, orgs, ns, js, wk, ih):
  match done:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(P.Walk, P.walk.step(orgs, ns, P.lean(js), wk), P.walk.step(orgs, ns, js, wk),
        walk_step_lean(orgs, ns, js, wk))
        : {P.walk(fuel, orgs, ns, P.lean(js), _) == P.walk(fuel, orgs, ns, js, P.walk.step(orgs, ns, js, wk)) : P.Walk}
      ih

# LAW: and so is the walk
law walk_lean:
  for fuel: Nat
  for +orgs: List<&2, L.Origin>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +wk: P.Walk
  {P.walk(fuel, orgs, ns, P.lean(js), wk) == P.walk(fuel, orgs, ns, js, wk) : P.Walk}

def walk_lean(fuel, orgs, ns, js, wk):
  match fuel:
    case 0n:
      {==}
    case 1n+ +f:
      walk_more_lean(P.walk.done(wk), f, orgs, ns, js, wk, walk_lean(f, orgs, ns, js, P.walk.step(orgs, ns, js, wk)))

# LAW: with the same fuel
law fuel_lean:
  for js: List<&2, W.Judged>
  {P.fuel.judged(P.lean(js)) == P.fuel.judged(js) : Nat}

def fuel_lean(js):
  match js:
    case []:
      {==}
    case W.Judged{_h, v} <> +t:
      match v:
        case W.No{_why}:
          fuel_lean(t)
        case W.Named{_names}:
          fuel_lean(t)
        case W.Ok{_fs, +ss}:
          %fuel_lean(t)
            : {P.fuel.judged(P.lean(W.Judged{_h, W.Ok{_fs, ss}} <> t))
              == Nat.add(P.fuel.imports(L.imports(ss)), _) : Nat}
          Equal.cong(Nat, Nat, n => Nat.add(n, P.fuel.judged(P.lean(t))),
            P.fuel.imports(L.imports(P.importers(ss))), P.fuel.imports(L.imports(ss)), importers_fuel(ss))

# LAW: so the walk from the project's sources is the same
law walk_of_lean:
  for +led: M.Read
  for listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.walk.of(led, listing, ns, P.lean(js)) == P.walk.of(led, listing, ns, js) : P.Walk}

def walk_of_lean(led, listing, ns, js):
  match listing:
    case W.Unlisted{_why}:
      {==}
    case W.Listed{+fs}:
      +qu = P.queue(led, fs, ns)
      +wk : P.Walk = P.Walk{qu, [], [], ""}
      %Equal.sym(Nat, P.fuel.judged(P.lean(js)), P.fuel.judged(js), fuel_lean(js))
        : {P.walk(Nat.add(1n, Nat.add(List.length(&2, String, qu), _)), L.ledger.read(led), ns, P.lean(js), wk)
          == P.walk(P.walk.fuel(qu, js), L.ledger.read(led), ns, js, wk) : P.Walk}
      walk_lean(P.walk.fuel(qu, js), L.ledger.read(led), ns, js, wk)

# LAW: and the walk from one package
law reach_lean:
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +hash: String
  {P.reach.of(ns, P.lean(js), hash) == P.reach.of(ns, js, hash) : P.Walk}

def reach_lean(ns, js, hash):
  +wk : P.Walk = P.Walk{[hash], [], [], ""}
  %Equal.sym(Nat, P.fuel.judged(P.lean(js)), P.fuel.judged(js), fuel_lean(js))
    : {P.walk(Nat.add(1n, Nat.add(1n, _)), [], ns, P.lean(js), wk)
      == P.walk(P.walk.fuel([hash], js), [], ns, js, wk) : P.Walk}
  walk_lean(P.walk.fuel([hash], js), [], ns, js, wk)

law reaches_lean:
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for nvs: List<&2, String>
  {P.reaches(ns, P.lean(js), nvs) == P.reaches(ns, js, nvs) : List<&2, P.Reach>}

def reaches_lean(ns, js, nvs):
  match nvs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(P.Walk, P.reach.of(ns, P.lean(js), L.name.find(ns, h)), P.reach.of(ns, js, L.name.find(ns, h)),
        reach_lean(ns, js, L.name.find(ns, h)))
        : {P.Reach{h, _} <> P.reaches(ns, P.lean(js), t) == P.reaches(ns, js, h <> t) : List<&2, P.Reach>}
      Equal.cong(List<&2, P.Reach>, List<&2, P.Reach>,
        rest => P.Reach{h, P.reach.of(ns, js, L.name.find(ns, h))} <> rest,
        P.reaches(ns, P.lean(js), t), P.reaches(ns, js, t), reaches_lean(ns, js, t))

# ---------------------------------------------------------------------------
# the names

# LAW: a package names the same packages
law srcs_lean:
  for found: P.Look
  {L.kids.named(P.pack.srcs(found.lean(found))) == L.kids.named(P.pack.srcs(found)) : List<&2, String>}

def srcs_lean(found):
  match found:
    case P.Absent{}:
      {==}
    case P.Found{v}:
      match v:
        case W.No{_why}:
          {==}
        case W.Named{_names}:
          {==}
        case W.Ok{_fs, +ss}:
          importers_named(ss)

law packs_named_lean:
  for +js: List<&2, W.Judged>
  for ps: List<&2, L.Pack>
  {P.packs.named(P.lean(js), ps) == P.packs.named(js, ps) : List<&2, String>}

def packs_named_lean(js, ps):
  match ps:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(P.Look, P.look(P.lean(js), L.pack.hash(h)), found.lean(P.look(js, L.pack.hash(h))),
        look_lean(js, L.pack.hash(h)))
        : {List.append(&2, String, L.kids.named(P.pack.srcs(_)), P.packs.named(P.lean(js), t))
          == P.packs.named(js, h <> t) : List<&2, String>}
      %Equal.sym(List<&2, String>, L.kids.named(P.pack.srcs(found.lean(P.look(js, L.pack.hash(h))))),
        L.kids.named(P.pack.srcs(P.look(js, L.pack.hash(h)))), srcs_lean(P.look(js, L.pack.hash(h))))
        : {List.append(&2, String, _, P.packs.named(P.lean(js), t)) == P.packs.named(js, h <> t) : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>,
        rest => List.append(&2, String, L.kids.named(P.pack.srcs(P.look(js, L.pack.hash(h)))), rest),
        P.packs.named(P.lean(js), t), P.packs.named(js, t), packs_named_lean(js, t))

law far_lean:
  for +led: M.Read
  for +js: List<&2, W.Judged>
  for +ps: List<&2, L.Pack>
  {P.named.far(led, P.lean(js), ps) == P.named.far(led, js, ps) : List<&2, String>}

def far_lean(led, js, ps):
  Equal.cong(List<&2, String>, List<&2, String>, rest => List.append(&2, String, L.ledger.tools(led), rest),
    P.packs.named(P.lean(js), ps), P.packs.named(js, ps), packs_named_lean(js, ps))

# LAW: a name is open alike
law name_open_lean:
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +rs: List<&2, String>
  for +nv: String
  {P.name.open(ns, P.lean(js), rs, nv) == P.name.open(ns, js, rs, nv) : Bool}

def name_open_lean(ns, js, rs, nv):
  Equal.cong(Bool, Bool, b => Bool.and(K.name.ok(nv), Bool.and(String.is_empty(L.name.find(ns, nv)),
      Bool.and(Bool.not(L.seen.holds(rs, nv)), b))),
    P.is.absent(P.look(P.lean(js), nv)), P.is.absent(P.look(js, nv)), absent_same(js, nv))

law names_open_lean:
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +rs: List<&2, String>
  for nvs: List<&2, String>
  {P.names.open(ns, P.lean(js), rs, nvs) == P.names.open(ns, js, rs, nvs) : List<&2, String>}

def names_open_lean(ns, js, rs, nvs):
  match nvs:
    case []:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, P.name.open(ns, P.lean(js), rs, h), P.name.open(ns, js, rs, h), name_open_lean(ns, js, rs, h))
        : {P.names.open.put(_, h, P.names.open(ns, P.lean(js), rs, t)) == P.names.open(ns, js, rs, h <> t)
          : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, rest => P.names.open.put(P.name.open(ns, js, rs, h), h, rest),
        P.names.open(ns, P.lean(js), rs, t), P.names.open(ns, js, rs, t), names_open_lean(ns, js, rs, t))

law names_ask_lean:
  for +hub: String
  for +js: List<&2, W.Judged>
  for nvs: List<&2, String>
  {P.names.ask(hub, P.lean(js), nvs) == P.names.ask(hub, js, nvs) : List<&2, W.Ask>}

def names_ask_lean(hub, js, nvs):
  match nvs:
    case []:
      {==}
    case +h <> +t:
      Equal.cong(Bool, List<&2, W.Ask>, b => P.names.ask.lock(Bool.not(b), hub, h <> t),
        P.is.absent(P.look(P.lean(js), W.lockfile())), P.is.absent(P.look(js, W.lockfile())),
        absent_same(js, W.lockfile()))

# LAW: and is refused alike
law why_lean:
  for found: P.Look
  for +nv: String
  {P.names.open.why(found.lean(found), nv) == P.names.open.why(found, nv) : String}

def why_lean(found, nv):
  match found:
    case P.Absent{}:
      {==}
    case P.Found{v}:
      match v:
        case W.No{_why}:
          {==}
        case W.Named{_names}:
          {==}
        case W.Ok{_fs, _ss}:
          {==}

law names_why_lean:
  for +lns: List<&2, L.Name>
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +rs: List<&2, String>
  for +need: List<&2, String>
  {P.names.why(lns, ns, P.lean(js), rs, need) == P.names.why(lns, ns, js, rs, need) : String}

def names_why_lean(lns, ns, js, rs, need):
  +bad = P.names.ruled(need)
  +nv = P.names.missing(ns, need)
  +gone = P.names.missing(lns, rs)
  Equal.cong(String, String, s => P.why.then(P.why.missing(bad, _u => K.unnamed.why(bad)), _v =>
      P.why.then(P.why.missing(gone, _w => P.names.unledgered.why(gone, lns)), _x =>
        P.why.missing(nv, _y => s))),
    P.names.open.why(P.look(P.lean(js), nv), nv), P.names.open.why(P.look(js, nv), nv),
    Equal.trans(String, P.names.open.why(P.look(P.lean(js), nv), nv), P.names.open.why(found.lean(P.look(js, nv)), nv),
      P.names.open.why(P.look(js, nv), nv),
      Equal.cong(P.Look, String, f => P.names.open.why(f, nv), P.look(P.lean(js), nv), found.lean(P.look(js, nv)),
        look_lean(js, nv)),
      why_lean(P.look(js, nv), nv)))

# ---------------------------------------------------------------------------
# the lock, and what a round asks

# a lock's end, over what a walk leaves to decide it
def end.of(
  asks: List<&2, String>,
  +led: M.Read,
  +ns: List<&2, L.Name>,
  +ps: List<&2, L.Pack>,
  need: List<&2, String>,
  +rs: List<&2, P.Reach>,
  why: String
) -> P.Doc:
  +y = P.why.then(why, _u => P.reaches.why(rs))
  P.doc.named(String.is_empty(y), y, asks, L.name.pairs(ns, need), P.closures(rs), M.hub_of(led), ps, L.pins(led))

law doc_bad_lean:
  for clean: Bool
  for +bad: String
  for asks: List<&2, String>
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  for +ps: List<&2, L.Pack>
  {P.doc.bad(clean, bad, asks, led, listing, ns, P.lean(js), ps)
    == P.doc.bad(clean, bad, asks, led, listing, ns, js, ps)
    : P.Doc}

def doc_bad_lean(clean, bad, asks, led, listing, ns, js, ps):
  match clean:
    case False{}:
      {==}
    case True{}:
      +rs = P.roots.named(P.listing.files(listing))
      +tools = L.ledger.tools(led)
      +need = List.append(&2, String, rs, P.named.far(led, js, ps))
      +lns = L.ledger.names(led)
      %Equal.sym(List<&2, String>, P.named.far(led, P.lean(js), ps), P.named.far(led, js, ps), far_lean(led, js, ps))
        : {end.of(asks, led, ns, ps, List.append(&2, String, rs, _), P.reaches(ns, P.lean(js), tools),
            P.names.why(lns, ns, P.lean(js), rs, List.append(&2, String, rs, _)))
          == P.doc.bad(True{}, bad, asks, led, listing, ns, js, ps) : P.Doc}
      %Equal.sym(List<&2, P.Reach>, P.reaches(ns, P.lean(js), tools), P.reaches(ns, js, tools),
        reaches_lean(ns, js, tools))
        : {end.of(asks, led, ns, ps, need, _, P.names.why(lns, ns, P.lean(js), rs, need))
          == P.doc.bad(True{}, bad, asks, led, listing, ns, js, ps) : P.Doc}
      Equal.cong(String, P.Doc, why => end.of(asks, led, ns, ps, need, P.reaches(ns, js, tools), why),
        P.names.why(lns, ns, P.lean(js), rs, need), P.names.why(lns, ns, js, rs, need),
        names_why_lean(lns, ns, js, rs, need))

law doc_gap_lean:
  for clean: Bool
  for +gap: String
  for wk: P.Walk
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.doc.gap(clean, gap, wk, led, listing, ns, P.lean(js)) == P.doc.gap(clean, gap, wk, led, listing, ns, js) : P.Doc}

def doc_gap_lean(clean, gap, wk, led, listing, ns, js):
  match clean:
    case False{}:
      {==}
    case True{}:
      match wk:
        case P.Walk{_queue, +packs, asks, +bad}:
          doc_bad_lean(String.is_empty(bad), bad, asks, led, listing, ns, js, packs)

# LAW: the same lock is decided
law decide_led_lean:
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.decide.led(led, listing, P.lean(js)) == P.decide.led(led, listing, js) : P.Doc}

def decide_led_lean(led, listing, js):
  +ns = P.table(led, js)
  %Equal.sym(List<&2, L.Name>, P.table(led, P.lean(js)), ns, table_lean(led, js))
    : {P.doc.gap(String.is_empty(P.need.why(led)), P.need.why(led), P.walk.of(led, listing, _, P.lean(js)), led,
        listing, _, P.lean(js)) == P.decide.led(led, listing, js) : P.Doc}
  %Equal.sym(P.Walk, P.walk.of(led, listing, ns, P.lean(js)), P.walk.of(led, listing, ns, js),
    walk_of_lean(led, listing, ns, js))
    : {P.doc.gap(String.is_empty(P.need.why(led)), P.need.why(led), _, led, listing, ns, P.lean(js))
      == P.decide.led(led, listing, js) : P.Doc}
  doc_gap_lean(String.is_empty(P.need.why(led)), P.need.why(led), P.walk.of(led, listing, ns, js), led, listing, ns, js)

law decide_stop_lean:
  for clean: Bool
  for +stop: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.decide.stop(clean, stop, led, listing, P.lean(js)) == P.decide.stop(clean, stop, led, listing, js) : P.Doc}

def decide_stop_lean(clean, stop, led, listing, js):
  match clean:
    case True{}:
      decide_led_lean(led, listing, js)
    case False{}:
      {==}

# LAW: a lock decided on the lean answers is the lock
law decide_lean:
  for ins: W.Inputs
  {P.decide.lean(ins) == P.decide(ins) : P.Doc}

def decide_lean(ins):
  match ins:
    case W.Inputs{+led, +stop, +listing, +js}:
      decide_stop_lean(String.is_empty(stop), stop, led, listing, js)

# LAW: so the plan is the plan
law plan_lean:
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  {P.plan.lean(nx, listing, replies) == P.plan.of(nx, listing, replies) : P.Plan}

def plan_lean(nx, listing, replies):
  +js = W.judged.of(nx, replies)
  Equal.cong(P.Doc, P.Plan, doc => P.made(nx, P.fetched(W.replies.of(nx, replies)), js, doc),
    P.decide.lean(W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.of(nx, listing), js}),
    P.decide(W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.of(nx, listing), js}),
    decide_lean(W.Inputs{Up.next.model(nx), Up.next.stop(nx), W.listing.of(nx, listing), js}))

law open_bad_lean:
  for clean: Bool
  for hs: List<&2, String>
  for +ps: List<&2, L.Pack>
  for +here: String
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.open.bad(clean, hs, ps, here, led, listing, ns, P.lean(js))
    == P.Open{P.wants.bad(clean, hs, here, L.ledger.read(led), M.hub_of(led)),
      P.names.wants.bad(clean, led, listing, ns, js, ps)} : P.Open}

def open_bad_lean(clean, hs, ps, here, led, listing, ns, js):
  match clean:
    case False{}:
      {==}
    case True{}:
      +as = P.asks.of(List.reverse(&2, String, hs), here, L.ledger.read(led), M.hub_of(led))
      +rs = P.roots.named(P.listing.files(listing))
      +far = P.named.far(led, js, ps)
      +goal : P.Open = P.Open{as, P.names.ask(M.hub_of(led), js, P.names.open(ns, js, rs, far))}
      %Equal.sym(List<&2, String>, P.named.far(led, P.lean(js), ps), far, far_lean(led, js, ps))
        : {P.Open{as, P.names.ask(M.hub_of(led), P.lean(js), P.names.open(ns, P.lean(js), rs, _))} == goal : P.Open}
      %Equal.sym(List<&2, String>, P.names.open(ns, P.lean(js), rs, far), P.names.open(ns, js, rs, far),
        names_open_lean(ns, js, rs, far))
        : {P.Open{as, P.names.ask(M.hub_of(led), P.lean(js), _)} == goal : P.Open}
      Equal.cong(List<&2, W.Ask>, P.Open, qs => P.Open{as, qs},
        P.names.ask(M.hub_of(led), P.lean(js), P.names.open(ns, js, rs, far)),
        P.names.ask(M.hub_of(led), js, P.names.open(ns, js, rs, far)),
        names_ask_lean(M.hub_of(led), js, P.names.open(ns, js, rs, far)))

law open_walk_lean:
  for wk: P.Walk
  for +here: String
  for +led: M.Read
  for +listing: W.Listing
  for +ns: List<&2, L.Name>
  for +js: List<&2, W.Judged>
  {P.open.walk(wk, here, led, listing, ns, P.lean(js))
    == P.Open{P.wants.walk(wk, here, L.ledger.read(led), M.hub_of(led)),
      P.names.wants.walk(wk, led, listing, ns, js)} : P.Open}

def open_walk_lean(wk, here, led, listing, ns, js):
  match wk:
    case P.Walk{_queue, +packs, hs, +bad}:
      open_bad_lean(String.is_empty(bad), hs, packs, here, led, listing, ns, js)

law open_gap_lean:
  for clean: Bool
  for +here: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.open.gap(clean, here, led, listing, P.lean(js))
    == P.Open{P.wants.gap(clean, P.walk.of(led, listing, P.table(led, js), js), here, L.ledger.read(led),
        M.hub_of(led)),
      P.names.wants.gap(clean, led, listing, js)} : P.Open}

def open_gap_lean(clean, here, led, listing, js):
  match clean:
    case False{}:
      {==}
    case True{}:
      +ns = P.table(led, js)
      +wk = P.walk.of(led, listing, ns, js)
      +goal : P.Open = P.Open{P.wants.walk(wk, here, L.ledger.read(led), M.hub_of(led)),
        P.names.wants.walk(wk, led, listing, ns, js)}
      %Equal.sym(List<&2, L.Name>, P.table(led, P.lean(js)), ns, table_lean(led, js))
        : {P.open.walk(P.walk.of(led, listing, _, P.lean(js)), here, led, listing, _, P.lean(js)) == goal : P.Open}
      %Equal.sym(P.Walk, P.walk.of(led, listing, ns, P.lean(js)), wk, walk_of_lean(led, listing, ns, js))
        : {P.open.walk(_, here, led, listing, ns, P.lean(js)) == goal : P.Open}
      open_walk_lean(wk, here, led, listing, ns, js)

law open_stop_lean:
  for clean: Bool
  for +here: String
  for +led: M.Read
  for +listing: W.Listing
  for +js: List<&2, W.Judged>
  {P.open.stop(clean, here, led, listing, P.lean(js))
    == P.Open{P.wants.stop(clean, here, led, listing, js), P.names.wants.stop(clean, led, listing, js)} : P.Open}

def open_stop_lean(clean, here, led, listing, js):
  match clean:
    case False{}:
      {==}
    case True{}:
      open_gap_lean(String.is_empty(P.need.why(led)), here, led, listing, js)

# LAW: one walk leaves the package questions and the name questions open that
# a walk for each would
law open_lean:
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  {P.open.of(here, nx, listing, replies)
    == P.Open{P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies)} : P.Open}

def open_lean(here, nx, listing, replies):
  open_stop_lean(String.is_empty(Up.next.stop(nx)), here, Up.next.model(nx), W.listing.of(nx, listing),
    P.scan(W.replies.of(nx, replies)))

# LAW: and so on a World
law open_world:
  for world: W.World
  {P.open(world) == P.Open{P.wants(world), P.wants.names(world)} : P.Open}

def open_world(world):
  match world:
    case W.World{+args, +ledger, +listing, +replies, +ups}:
      open_lean(W.here.of(args), W.next(args, ledger, ups), listing, replies)

# LAW: with the upgrade decided, a step asks what the two walks would, or runs
# the plan
law step_lean:
  for +here: String
  for +nx: Up.Next
  for +listing: W.Listing
  for +replies: List<&2, W.Reply>
  {P.step.ups([], here, nx, listing, replies)
    == P.step.pkgs(P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies), nx, listing, replies)
    : P.Step}

def step_lean(here, nx, listing, replies):
  Equal.cong(P.Open, P.Step, open => P.step.open(open, nx, listing, replies), P.open.of(here, nx, listing, replies),
    P.Open{P.wants.of(here, nx, listing, replies), P.names.wants.of(nx, listing, replies)},
    open_lean(here, nx, listing, replies))
