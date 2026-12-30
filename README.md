![ez](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/ez.png)

# ez

Project manager for [Bend 2](https://github.com/bendlang/bend): initialize projects, manage and lock dependencies, build, run, test, prove, and install Bend tools.

See [docs/guide.md](docs/guide.md) for detailed documentation.

## Install

### Bend (without ez)

Build `ez` from the Bend hub (published as `ezx`). Create `t.bend`:

<!-- x-release-please-start-version -->

```bend
import ezx@1.54.0.0/main.bend as Ez

def main() -> IO(Unit):
  Ez.main()
```

<!-- x-release-please-end -->

Build it (`bend` fetches `ez` and its dependencies on first build):

```bash
bend t.bend -o ez
./ez --help
```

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

Initialize a project from the [flake example](examples/flake/):

```bash
nix flake init -t github:Emerging-Patterns/ez
nix build
nix flake check
nix develop
```
