# hub/newest: which version of a package the hub calls the newest, read from
# its answer to `GET <hub>/name/<name>`, a JSON object with the package's
# `name` and, under `latest`, that version and its hash. `ez add <name>`
# takes the version (laws/BareNameAddsNewest.bend), and `ez lock --upgrade`
# moves a hub package to it (laws/UpgradeMovesHub.bend).
#
# Trusted, not proved: the hub's `latest` is the newest version. Its versions
# only go up, by its guide, https://hub.bend-lang.com/guide.
import Base
import ezjson@1.5.0.0/main.bend as Json
import ezjson@1.5.0.0/src/value.bend as Value

# a string read, "" when there is none
def text.of(said: Maybe<&2, String>) -> String:
  match said:
    case None{}:
      ""
    case Some{text}:
      text

# the version the hub calls the newest, as its answer gives it
def version(said: Value.Json) -> String:
  text.of(Json.as_str(Json.get(Json.get(said, "latest"), "version")))

# the newest version of a package: its `<name>@<version>` and its hash, each
# as the hub's answer gives it
type Latest is Data:
  Latest{nv: String, hash: String}

# the newest version an answer names, once it is read as JSON. One that is no
# JSON names none.
def latest.of(got: Maybe<&2, Value.Json>) -> Latest:
  match got:
    case None{}:
      Latest{"", ""}
    case Some{+val}:
      Latest{text.of(Json.as_str(Json.get(val, "name"))) ++ "@" ++ version(val),
        text.of(Json.as_str(Json.get(Json.get(val, "latest"), "hash")))}

# the newest version an answer names
def latest(text: String) -> Latest:
  latest.of(Json.parse(text))
