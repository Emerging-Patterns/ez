# proofs of laws/BareTreeReadByLock.bend
import Base
import ../src/check/eq.bend as Eq
import ../src/lock/lock.bend as L
import ../src/lock/world.bend as W
import ../src/hub/hub.bend as Web
import ../laws/BareTreeReadByLock.bend as Laws
import ../laws/defs/LockInputs.bend as D1

# whether there is a manifest, and what it says
def there(got: Maybe<&2, String>) -> Bool:
  match got:
    case Some{_text}:
      True{}
    case None{}:
      False{}

def text(got: Maybe<&2, String>) -> String:
  match got:
    case Some{t}:
      t
    case None{}:
      ""

# LAW: a recorded manifest answers when the tree it was judged with passed
law judged.answers:
  for v: W.Verdict
  for +manifest: String
  {W.bare.judged(v, manifest)
    == Bool.pick(Maybe<&2, String>, D1.passed(v), Some{manifest}, None{}) : Maybe<&2, String>}

def judged.answers(v, _manifest):
  match v:
    case W.Ok{_fs, _ss}:
      {==}
    case W.No{_why}:
      {==}
    case W.Named{_names}:
      {==}

def Laws.bare_answers_when_whole(text, hash, ss):
  +manifest = W.recorded(text, hash)
  judged.answers(W.body(hash, manifest, ss), manifest)

# LAW: whether there is one is whether that tree passed
law judged.there:
  for v: W.Verdict
  for +manifest: String
  {there(W.bare.judged(v, manifest)) == D1.passed(v) : Bool}

def judged.there(v, _manifest):
  match v:
    case W.Ok{_fs, _ss}:
      {==}
    case W.No{_why}:
      {==}
    case W.Named{_names}:
      {==}

# LAW: and one there is the recorded one
law judged.text:
  for v: W.Verdict
  for +manifest: String
  for +got: String
  for e: {W.bare.judged(v, manifest) == Some{got} : Maybe<&2, String>}
  {manifest == got : String}

def judged.text(v, manifest, got, e):
  match v:
    case W.Ok{_fs, _ss}:
      Equal.cong(Maybe<&2, String>, String, m => text(m), Some{manifest}, Some{got}, e)
    case W.No{_why}:
      Eq.bit.absurd(&2, {manifest == got : String},
        Equal.cong(Maybe<&2, String>, Bool, m => there(m), None{}, Some{got}, e))
    case W.Named{_names}:
      Eq.bit.absurd(&2, {manifest == got : String},
        Equal.cong(Maybe<&2, String>, Bool, m => there(m), None{}, Some{got}, e))

def Laws.bare_passes(text, hash, ss, manifest, e):
  +made = W.recorded(text, hash)
  %judged.text(W.body(hash, made, ss), made, manifest, e)
    : {D1.passed(W.body(hash, _, ss)) == True{} : Bool}
  Equal.trans(Bool, D1.passed(W.body(hash, made, ss)), there(W.bare(text, hash, ss)), True{},
    Equal.sym(Bool, there(W.bare(text, hash, ss)), D1.passed(W.body(hash, made, ss)),
      judged.there(W.body(hash, made, ss), made)),
    Equal.cong(Maybe<&2, String>, Bool, m => there(m), W.bare(text, hash, ss), Some{manifest}, e))

# LAW: bytes that pass came with the manifest their name is the digest of
law named.passed:
  for +ok: Bool
  for +hash: String
  for +manifest: String
  for +ss: List<&2, String>
  for e: {D1.passed(W.body.named(ok, hash, manifest, ss)) == True{} : Bool}
  {ok == True{} : Bool}

def named.passed(ok, _hash, _manifest, _ss, e):
  match ok:
    case True{}:
      {==}
    case False{}:
      e

def Laws.bare_named_by_manifest(text, hash, ss, manifest, e):
  named.passed(Web.matches(L.want(hash), manifest), hash, manifest, ss,
    Laws.bare_passes(text, hash, ss, manifest, e))
