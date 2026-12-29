# In each round `ez lock` finds what it still has to ask by walking the
# packages the project imports, and when nothing is left to ask, it makes its
# plan. Two kinds of question come out of the walk: the packages nothing has
# answered for (`P.wants`), and the names (`P.wants.names`). The round walks
# once for both, and it walks answers that hold only the texts that import a
# package, since a walk reads nothing of the others (`P.lean`).
#
# That changes nothing a round does: it asks the upgrade's questions first,
# then the packages', then the names', each as its own walk over the whole
# answers would find them, and then runs `ez lock`'s plan
# (`round_is_the_walks`). `ez doctor` reads the same questions and the same
# decision for its lock check (`one_walk_asks_both`,
# `lean_walk_decides_alike`).
import Base
import ../src/lock/world.bend as W
import ../src/lock/plan.bend as P
import ../src/lock/up.bend as Up

# what a round does with its questions about names, or with none left. Law
# vocabulary: ez never calls it.
def names.first(names: List<&2, W.Ask>, world: W.World) -> P.Step:
  match names:
    case []:
      P.Run{P.plan(world)}
    case h <> t:
      P.Asking{[], [], h <> t}

# with those about packages. Law vocabulary.
def pkgs.first(asks: List<&2, W.Ask>, names: List<&2, W.Ask>, world: W.World) -> P.Step:
  match asks:
    case []:
      names.first(names, world)
    case h <> t:
      P.Asking{h <> t, [], names}

# and with the upgrade's. Law vocabulary.
def ups.first(ups: List<&2, Up.Ask>, +world: W.World) -> P.Step:
  match ups:
    case []:
      pkgs.first(P.wants(world), P.wants.names(world), world)
    case h <> t:
      P.Asking{[], P.queries(W.args.here(world), h <> t), []}

# LAW: a round asks the upgrade's questions, or else the packages' with the
# names', or else the names', or else runs the plan
law round_is_the_walks:
  for +world: W.World
  {P.step(world) == ups.first(P.wants.up(world), world) : P.Step}

# LAW: one walk finds the questions about packages and the questions about
# names
law one_walk_asks_both:
  for world: W.World
  {P.open(world) == P.Open{P.wants(world), P.wants.names(world)} : P.Open}

# LAW: and what is decided over the texts that import a package is what is
# decided over all of them
law lean_walk_decides_alike:
  for world: W.World
  {P.decided(world) == P.decide(W.inputs(world)) : P.Doc}
