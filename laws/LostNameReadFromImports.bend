# A git package keeps its name when the lock that held it is gone. One
# checkout can have three names: today's, the one bend gave it before 2.0.40,
# without its README, and the one before 2.0.27, without its README and its
# LICENSE files. A lock says which one a project uses. With no lock to read
# (it was deleted, or ez.toml's section was edited), `ez lock` takes the first
# of the three that the project's own import lines name, and today's when they
# name none of them.
#
# Without this a project that imports an older name locks its dependency under
# today's, which nothing imports, and looks for the imported one on the hub.
#
# The import lines read are the ones the lock is made from: those of the
# sources git tracks, outside `.ez/`. That git is asked for the same files
# both times is trusted in src/lock/run.bend.
#
# also rests on: laws/OpenAskResolved.bend, for what an ask resolves to under
# that name, and laws/GitNamedWithoutReadme.bend, for the package an older
# name locks.
import Base
import ../src/pkg/pkg.bend as K
import ../src/lock/lock.bend as L
import ../src/lock/plan.bend as P
import ../src/lock/world.bend as W
import ../src/lock/up.bend as Up
import ../src/lock/open.bend as Open

# the name of a package without its README. Law vocabulary, like the next two.
def readmeless(fs: List<&2, K.Item>) -> String:
  Up.hash.of(K.manifest.lines(K.readmeless(fs)))

# the name of one without its README and its LICENSE files
def bare(fs: List<&2, K.Item>) -> String:
  Up.hash.of(K.manifest.lines(K.bare(K.readmeless(fs))))

# the lock's sources, as the answer an open ask reads
def found(fs: List<&2, W.Source>) -> List<&2, Up.Found>:
  match fs:
    case []:
      []
    case W.Source{at, text} <> t:
      Up.Found{at, text} <> found(t)

# LAW: a project that imports today's name gets it
law todays_name_kept:
  for +hash: String
  for +fs: List<&2, K.Item>
  for +used: List<&2, String>
  for today: {L.seen.holds(used, hash) == True{} : Bool}
  {Open.git.name(hash, fs, used) == hash : String}

# LAW: one that imports the name without the README, and not today's, gets
# that one
law readmeless_name_kept:
  for +hash: String
  for +fs: List<&2, K.Item>
  for +used: List<&2, String>
  for today: {L.seen.holds(used, hash) == False{} : Bool}
  for older: {L.seen.holds(used, readmeless(fs)) == True{} : Bool}
  {Open.git.name(hash, fs, used) == readmeless(fs) : String}

# LAW: one that imports the name without the README and the LICENSE files, and
# neither of the others, gets that one
law bare_name_kept:
  for +hash: String
  for +fs: List<&2, K.Item>
  for +used: List<&2, String>
  for today: {L.seen.holds(used, hash) == False{} : Bool}
  for older: {L.seen.holds(used, readmeless(fs)) == False{} : Bool}
  for oldest: {L.seen.holds(used, bare(fs)) == True{} : Bool}
  {Open.git.name(hash, fs, used) == bare(fs) : String}

# LAW: and one that imports none of them gets today's
law unimported_takes_todays:
  for +hash: String
  for +fs: List<&2, K.Item>
  for +used: List<&2, String>
  for today: {L.seen.holds(used, hash) == False{} : Bool}
  for older: {L.seen.holds(used, readmeless(fs)) == False{} : Bool}
  for oldest: {L.seen.holds(used, bare(fs)) == False{} : Bool}
  {Open.git.name(hash, fs, used) == hash : String}

# LAW: the imports read are every package the lock's own sources import, the
# ones its walk starts from
law imports_are_roots:
  for fs: List<&2, W.Source>
  {Open.imported(found(fs)) == P.roots(fs) : List<&2, String>}
