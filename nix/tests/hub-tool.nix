# A tool pinned by its hub name, built by toolPackage with no network. The
# project's `[tools.hub-tool]` is `hub = "hub-tool@0.1.0.0"`, a published
# program that imports `named-library@0.1.0.0/lib.bend`, so the build passes
# only when the tool is taken from the package the lock gives the name, with
# the packages and names its `[closures]` entry covers
# (laws/HubToolBuiltFromLock.bend). The project imports a package of its own,
# other-library, that the tool does not, and `hub` below does not serve it:
# a tool built with the whole of the project's lock fails the evaluation.
#
# ./hub-tool holds the ledger and the lock `ez add other-library@0.1.0.0` and
# `ez lock` wrote against a local hub (`python3 -m http.server` over the three
# packages and a `name/<name>@<version>` file for each; both files name it at
# 127.0.0.1:1 since). The Bend sources are strings here for the reason
# named.nix gives.
{ pkgs, bend, nativeBuildInputs ? [ ] }:

let
  lib = pkgs.lib;
  src = ./hub-tool;
  doc = builtins.fromTOML (builtins.readFile (src + "/ez.lock.toml"));

  # the hub's files, by the path bend-lib.nix asks for under the lock's hub
  hub = {
    "0x5c91a927dfd42412df799159c017e177/lib.bend" =
      "# the library named-dependency imports by its hub name\nimport Base\n\ndef answer() -> U32:\n  42\n";
    "0x56de0ec2b488994ac4105f58c5c6001e/main.bend" =
      "# a program published on the hub, importing a library by its hub name\nimport Base\nimport named-library@0.1.0.0/lib.bend as L\n\ndef main() -> U32:\n  L.answer()\n";
  };

  fetchurl = { url, sha256, name }:
    let
      at = lib.removePrefix "${doc.lock.hub}/" url;
      text = hub.${at} or (throw "hub-tool fixture: the tool does not need ${url}");
      got = builtins.hashString "sha256" text;
    in
    if got != sha256 then
      throw "hub-tool fixture: ${url} hashes to ${got}, and the lock says ${sha256}"
    else
      builtins.toFile name text;

  # lib.nix as a flake gets it, except that bend-lib.nix fetches from `hub`
  ez = import ../lib.nix {
    inherit bend;
    pkgs = pkgs // {
      callPackage = f: args: pkgs.callPackage f ({ inherit fetchurl; } // args);
    };
  };

  tool = ez.toolPackage { name = "hub-tool"; inherit src nativeBuildInputs; };
in
assert tool.version == "0.1.0.0";
assert doc.packages ? ${doc.names."other-library@0.1.0.0"};
pkgs.runCommand "hub-tool" { } ''
  got=$(${tool}/bin/hub-tool 2>&1)
  printf '%s\n' "$got" | grep -qx 42 || { echo "hub-tool said: $got"; exit 1; }
  echo ok > $out
''
