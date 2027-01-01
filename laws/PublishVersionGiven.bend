# A `publish-as` with no `version` is a package whose version is given when it
# is published: other members import it by its hash, as one with neither key,
# and `ez publish --version MAJOR.MINOR.PATCH` publishes it as
# `<publish-as>@<version>.0`. Without the option `ez publish` refuses and names
# both ways to give one. `--version` beside a `version` in ez.toml passes when
# the two are the same and is refused, naming both, when they differ, and
# `--version` without `publish-as` is refused. A ledger with both keys or with
# neither is imported and published as before the option existed.
#
# This guarantee is proved over the two readings of the keys in
# `src/pub/plan.bend`: `PP.naming`, which says how a member is imported, and
# `PP.publishing`, which says how `ez publish` names the upload, given what
# `--version` said, if anything. That the word after `--version` reaches the
# planner is trusted in src/ez/app.bend.
import Base
import ../src/pkg/pkg.bend as K
import ../src/pub/plan.bend as PP

# LAW: a good `publish-as` with no `version` is imported by its hash, as a
# ledger with neither key is
law name_alone_is_hash:
  for +pa: String
  for +pv: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  for en: {True{} == K.name.part(pa) : Bool}
  {PP.naming(pa, pv) == PP.ByHash{} : PP.Named}

# LAW: one that is not a hub name is refused, with a version or without
law bad_name_alone_refused:
  for +pa: String
  for +pv: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  for en: {False{} == K.name.part(pa) : Bool}
  {PP.naming(pa, pv) == PP.Unnamed{PP.why.name(pa)} : PP.Named}

# LAW: publishing it with no `--version` is refused, naming both ways to give
# one
law name_needs_version:
  for +pa: String
  for +pv: String
  for +e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  for en: {True{} == K.name.part(pa) : Bool}
  {PP.publishing(pa, pv, None{}) == PP.Unnamed{PP.why.unversioned(pa)} : PP.Named}

# LAW: and with `--version` it goes under the name at that version
law given_version_names:
  for +pa: String
  for +pv: String
  for +v: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  for en: {True{} == K.name.part(pa) : Bool}
  for ev: {True{} == PP.semver(v) : Bool}
  {PP.publishing(pa, pv, Some{v}) == PP.ByName{pa ++ "@" ++ v ++ ".0"} : PP.Named}

# LAW: a `--version` that is not MAJOR.MINOR.PATCH is refused
law given_bad_version_refused:
  for +pa: String
  for +pv: String
  for +v: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  for en: {True{} == K.name.part(pa) : Bool}
  for ev: {False{} == PP.semver(v) : Bool}
  {PP.publishing(pa, pv, Some{v}) == PP.Unnamed{PP.why.asked(v)} : PP.Named}

# LAW: beside a `version` in ez.toml, the same one changes nothing
law given_same_version:
  for +pa: String
  for +pv: String
  for +v: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {False{} == String.is_empty(pv) : Bool}
  for es: {True{} == String.eq(pv, v) : Bool}
  {PP.publishing(pa, pv, Some{v}) == PP.naming(pa, pv) : PP.Named}

# LAW: and another one is refused, naming both
law given_other_version_refused:
  for +pa: String
  for +pv: String
  for +v: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {False{} == String.is_empty(pv) : Bool}
  for es: {False{} == String.eq(pv, v) : Bool}
  {PP.publishing(pa, pv, Some{v}) == PP.Unnamed{PP.why.differs(v, pv)} : PP.Named}

# LAW: `--version` for a ledger with neither key is refused: there is no name
# for it to be a version of
law given_version_needs_name:
  for +pa: String
  for +pv: String
  for +v: String
  for e0: {True{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  {PP.publishing(pa, pv, Some{v}) == PP.Unnamed{PP.why.nameless(v)} : PP.Named}

# LAW: and `version` without `publish-as` stays refused, whatever the option
# says
law given_version_and_no_name:
  for +pa: String
  for +pv: String
  for +v: String
  for e0: {True{} == String.is_empty(pa) : Bool}
  for e1: {False{} == String.is_empty(pv) : Bool}
  {PP.publishing(pa, pv, Some{v}) == PP.naming(pa, pv) : PP.Named}

# LAW: a ledger with both keys is published as it is imported, as before
law both_keys_as_before:
  for +pa: String
  for +pv: String
  for e0: {False{} == String.is_empty(pa) : Bool}
  for e1: {False{} == String.is_empty(pv) : Bool}
  {PP.publishing(pa, pv, None{}) == PP.naming(pa, pv) : PP.Named}

# LAW: and so is one with neither
law neither_key_as_before:
  for +pa: String
  for +pv: String
  for e0: {True{} == String.is_empty(pa) : Bool}
  for e1: {True{} == String.is_empty(pv) : Bool}
  {PP.publishing(pa, pv, None{}) == PP.naming(pa, pv) : PP.Named}
