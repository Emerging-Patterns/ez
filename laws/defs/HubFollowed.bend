# which hub packages an upgrade looks for a newer version of, and what the hub
# answered about one
import Base
import ../../src/ez/named.bend as Named
import ../../src/ledger/manifest.bend as M
import ../../src/ledger/upgrade.bend as U
import ../../src/lock/up.bend as Up
import ../../src/lock/world.bend as W
import ./LockInputs.bend as D1

# whether an upgrade given `--package only`, "" for a plain one, looks for a
# newer version of the entry named `name`, whose source is `src`
def followed(+only: String, +name: String, +src: M.Source) -> Bool:
  Bool.and(Bool.and(U.chosen(only, name), Bool.not(String.is_empty(D1.hub.version(src)))),
    Bool.or(Bool.not(String.is_empty(only)), String.eq(name, Named.hub.part(D1.hub.version(src)))))

# what the hub answered about the versions of the package `<name>@<version>`
def answered(+w: W.World, +nv: String) -> Up.Said:
  Up.text.said(D1.ups(w), Up.HubName{M.hub_of(W.parsed(W.ledger.of(w))), Named.hub.part(nv)})
