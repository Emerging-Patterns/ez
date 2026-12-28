# ez/version: which ez this is, as `ez --version` prints it and `ez doctor`
# opens with it (laws/VersionNamesBuild.bend).
#
# Trusted, not proved: the release is the one this source is tagged with,
# which release-please rewrites here with each release, and the commit is the
# one it was built from, which flake.nix writes into ez/build_rev.bend before
# bend runs. A build without the flake, from the hub or by `bend -o`, has no
# commit to name.
import Base
import ./build_rev.bend as Rev

# the release
def release() -> String:
  "1.43.0" # x-release-please-version

# a release, with the short commit in parentheses when the build has one
def at(+rel: String, +rev: String) -> String:
  Bool.pick(String, String.is_empty(rev), rel, rel ++ " (" ++ rev ++ ")")

# this ez's release, and its short commit when the build has one
def text() -> String:
  at(release(), Rev.text())
