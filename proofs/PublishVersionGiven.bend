# proofs of laws/PublishVersionGiven.bend
import Base
import ../src/pkg/pkg.bend as K
import ../src/pub/plan.bend as PP
import ../laws/PublishVersionGiven.bend as Laws

# Each emptiness test, name check and comparison is rewritten to the answer
# its premise gives, and the reading computes to the arm it picks.
def Laws.name_alone_is_hash(pa, pv, e0, e1, en):
  %e0 : {PP.naming.go(_, String.is_empty(pv), pa, pv) == PP.ByHash{} : PP.Named}
  %e1 : {PP.naming.go(False{}, _, pa, pv) == PP.ByHash{} : PP.Named}
  %en : {PP.naming.alone(_, pa) == PP.ByHash{} : PP.Named}
  {==}

def Laws.bad_name_alone_refused(pa, pv, e0, e1, en):
  %e0 : {PP.naming.go(_, String.is_empty(pv), pa, pv) == PP.Unnamed{PP.why.name(pa)} : PP.Named}
  %e1 : {PP.naming.go(False{}, _, pa, pv) == PP.Unnamed{PP.why.name(pa)} : PP.Named}
  %en : {PP.naming.alone(_, pa) == PP.Unnamed{PP.why.name(pa)} : PP.Named}
  {==}

def Laws.name_needs_version(pa, pv, e0, e1, en):
  %Equal.sym(PP.Named, PP.naming(pa, pv), PP.ByHash{}, Laws.name_alone_is_hash(pa, pv, e0, e1, en))
    : {PP.publishing.unasked(_, String.is_empty(pa), pa) == PP.Unnamed{PP.why.unversioned(pa)} : PP.Named}
  %e0 : {PP.publishing.unasked(PP.ByHash{}, _, pa) == PP.Unnamed{PP.why.unversioned(pa)} : PP.Named}
  {==}

def Laws.given_version_names(pa, pv, v, e0, e1, en, ev):
  %e0 : {PP.publishing.asked(_, pa, pv, v) == PP.ByName{pa ++ "@" ++ v ++ ".0"} : PP.Named}
  %e1 : {PP.publishing.named(_, pa, pv, v) == PP.ByName{pa ++ "@" ++ v ++ ".0"} : PP.Named}
  %en : {PP.publishing.given(_, PP.semver(v), pa, v) == PP.ByName{pa ++ "@" ++ v ++ ".0"} : PP.Named}
  %ev : {PP.publishing.given(True{}, _, pa, v) == PP.ByName{pa ++ "@" ++ v ++ ".0"} : PP.Named}
  {==}

def Laws.given_bad_version_refused(pa, pv, v, e0, e1, en, ev):
  %e0 : {PP.publishing.asked(_, pa, pv, v) == PP.Unnamed{PP.why.asked(v)} : PP.Named}
  %e1 : {PP.publishing.named(_, pa, pv, v) == PP.Unnamed{PP.why.asked(v)} : PP.Named}
  %en : {PP.publishing.given(_, PP.semver(v), pa, v) == PP.Unnamed{PP.why.asked(v)} : PP.Named}
  %ev : {PP.publishing.given(True{}, _, pa, v) == PP.Unnamed{PP.why.asked(v)} : PP.Named}
  {==}

def Laws.given_same_version(pa, pv, v, e0, e1, es):
  %e0 : {PP.publishing.asked(_, pa, pv, v) == PP.naming(pa, pv) : PP.Named}
  %e1 : {PP.publishing.named(_, pa, pv, v) == PP.naming(pa, pv) : PP.Named}
  %es : {PP.publishing.both(_, pa, pv, v) == PP.naming(pa, pv) : PP.Named}
  {==}

def Laws.given_other_version_refused(pa, pv, v, e0, e1, es):
  %e0 : {PP.publishing.asked(_, pa, pv, v) == PP.Unnamed{PP.why.differs(v, pv)} : PP.Named}
  %e1 : {PP.publishing.named(_, pa, pv, v) == PP.Unnamed{PP.why.differs(v, pv)} : PP.Named}
  %es : {PP.publishing.both(_, pa, pv, v) == PP.Unnamed{PP.why.differs(v, pv)} : PP.Named}
  {==}

def Laws.given_version_needs_name(pa, pv, v, e0, e1):
  %e0 : {PP.publishing.asked(_, pa, pv, v) == PP.Unnamed{PP.why.nameless(v)} : PP.Named}
  %e1 : {PP.publishing.nameless(_, pa, pv, v) == PP.Unnamed{PP.why.nameless(v)} : PP.Named}
  {==}

def Laws.given_version_and_no_name(pa, pv, v, e0, e1):
  %e0 : {PP.publishing.asked(_, pa, pv, v) == PP.naming(pa, pv) : PP.Named}
  %e1 : {PP.publishing.nameless(_, pa, pv, v) == PP.naming(pa, pv) : PP.Named}
  {==}

# with both keys `naming` answers a name or a refusal, never a hash, so the
# reading with no option passes it through
def unasked_both(
  name: Bool,
  ver: Bool,
  +pa: String,
  +pv: String
) ->
  {PP.publishing.unasked(PP.naming.both(name, ver, pa, pv), False{}, pa) == PP.naming.both(name, ver, pa, pv)
    : PP.Named}:
  match name:
    case False{}:
      {==}
    case True{}:
      match ver:
        case False{}:
          {==}
        case True{}:
          {==}

def Laws.both_keys_as_before(pa, pv, e0, e1):
  %e0 : {PP.publishing.unasked(PP.naming.go(_, String.is_empty(pv), pa, pv), _, pa) == PP.naming.go(_,
    String.is_empty(pv), pa, pv) : PP.Named}
  %e1 : {PP.publishing.unasked(PP.naming.go(False{}, _, pa, pv), False{}, pa) == PP.naming.go(False{}, _, pa, pv)
    : PP.Named}
  unasked_both(K.name.part(pa), PP.semver(pv), pa, pv)

def Laws.neither_key_as_before(pa, pv, e0, e1):
  %e0 : {PP.publishing.unasked(PP.naming.go(_, String.is_empty(pv), pa, pv), _, pa) == PP.naming.go(_,
    String.is_empty(pv), pa, pv) : PP.Named}
  %e1 : {PP.publishing.unasked(PP.naming.go(True{}, _, pa, pv), True{}, pa) == PP.naming.go(True{}, _, pa, pv)
    : PP.Named}
  {==}
