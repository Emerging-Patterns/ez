# AGENTS.md

## Architecture

Each command is a pure planner (`src/<cmd>/plan.bend`) over a `World` (`src/<cmd>/world.bend`), run by a thin interpreter (`src/<cmd>/run.bend`).

The published entry is `main.bend` (`ezx`). Nothing reachable from `main.bend` may import `LAWS.bend`, `PROOF.bend`, `laws/`, `proofs/`, `src/check/`, or `tests/`.

## Build and check

```bash
sh bootstrap.sh
mkdir -p bin
BEND_LIB=$PWD/.ez/lib bend main.bend -o bin/ez.bin
bin/ez.bin prove
bin/ez.bin tool run bolt check --RTS +RTS --gpu off -RTS
bin/ez.bin lock          # must leave ez.lock.toml unchanged unless intended
nix flake check
```

## Project rules

- **Proofs, not tests.** State guarantees as quantified laws in `laws/<Name>.bend` with proofs in `proofs/<Name>.bend`, imported only by root `LAWS.bend` and `PROOF.bend` (shared helpers in `laws/defs/` and `proofs/lemmas/`). Break each new law once to verify the gate catches it, then restore it.
- **Keep planners pure.** Decisions belong in planners; mark interpreter and external-tool assumptions with `# Trusted, not proved:` on the code that makes them.
- **Verify behavior changes on the binary.** Reproduce the old behavior with the old build, then show the new one.
- **CLI conventions.** When stuck on a design choice, follow `cargo` or `uv` and record the choice in the PR description.
- **Never lower bolt levels** or add suppressions to get green.
- **Never publish to the hub**, even for testing. Use `BEND_HUB=http://127.0.0.1:1`, a local fake hub, or a fake `bend`.
- **Docs.** Plain prose, no em dashes anywhere, short README (`docs/guide.md` holds command reference).
- **Commits and PRs.** Conventional Commits (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`), one change per PR, merge only on green CI.
