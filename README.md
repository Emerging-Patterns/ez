# ez

Project manager for [Bend 2](https://github.com/bendlang/bend): initialize projects, manage and lock dependencies, build, run, test, prove, and install Bend tools.

See [docs/guide.md](docs/guide.md) for detailed documentation.

## Install

Requires Bend 2.0.40+, `clang`, and `git`.

### Bend (without ez)

Build `ez` from the Bend hub (published as `ezx`). Create `t.bend`:

<!-- x-release-please-start-version -->

```bend
import ezx@1.53.0.0/main.bend as Ez

def main() -> IO(Unit):
  Ez.main()
```

<!-- x-release-please-end -->

Build it (`bend` fetches `ez` and its dependencies on first build):

```bash
curl -fsSL https://bend-lang.com/install.sh | sh
bend t.bend -o ez
./ez --help
```

<!-- x-release-please-start-version -->

Or pin by content hash using [https://hub.bend-lang.com/name/ezx@1.53.0.0](https://hub.bend-lang.com/name/ezx@1.53.0.0).

<!-- x-release-please-end -->

Or build from a clone:

```bash
git clone https://github.com/Emerging-Patterns/ez
cd ez
sh bootstrap.sh
mkdir -p bin
BEND_LIB=$PWD/.ez/lib bend main.bend -o bin/ez.bin
```

Put `bin/ez.bin` on your `PATH` as `ez`. Optionally add `ezx` alongside it:

```sh
printf '%s\n' '#!/bin/sh' 'exec ez tool run "$@"' > ezx && chmod +x ezx
```

### With ez

Easily install the ledger library with `ez`:

```bash
ez add Emerging-Patterns/ez
```

### With Nix

Provides `ez` and `ezx`:

```bash
nix profile install github:Emerging-Patterns/ez
```

## Usage

### Project workflow

```bash
git init myapp && cd myapp
ez init myapp --description "my first app"
git add -A
ez add ezjson
ez add Emerging-Patterns/snap
ez lock
ez run
```

Run or install a Bend repo's binary directly:

```bash
ezx Emerging-Patterns/bolt check
ez tool install Emerging-Patterns/bolt
```

Run `ez help` for available commands and `ez help <cmd>` for flags.

### With Nix

A working `flake.nix` for an `ez` project (providing `nix build`, `nix flake check`, and `nix develop`):

```nix
{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    ez = {
      url = "github:Emerging-Patterns/ez";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, ez }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      eachSystem = f: nixpkgs.lib.genAttrs systems (system: f system);
    in {
      packages = eachSystem (system: {
        default = ez.lib.${system}.mkPackage {
          bend = ez.packages.${system}.bend;
          src = self;
        };
      });

      checks = eachSystem (system: {
        proofs = ez.lib.${system}.mkProofs {
          ez = ez.packages.${system}.default;
          src = self;
        };
      });

      devShells = eachSystem (system: {
        default = ez.lib.${system}.mkShell {
          src = self;
          packages = [
            ez.packages.${system}.default
            ez.packages.${system}.bend
            ez.lib.${system}.bend-cc
          ];
        };
      });
    };
}
```
