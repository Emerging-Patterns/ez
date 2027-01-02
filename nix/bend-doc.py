"""bend-doc <block.bend>: check one documentation block against this checkout.

doccmd writes each block to a file in a directory beside the document, under as
many blank lines as stand above it there, and runs this on the file. What a
block needs before bend can judge it:

- An import of the documented package names a hub version, the next release's
  on a release pull request, where the hub has no such version yet. It is read
  from this checkout, whatever the version, `X.Y.Z.0` included. The package is
  the nearest ez.toml's, by `publish-as` when it has one, otherwise `name`.
- bend takes imports only at the top of a file. In a group of blocks a later
  block's imports move up into the blank lines, so every line keeps the number
  it has in the document.
- bend fails a program that reaches an effect or an `@unsafe` def even when
  all of it type-checks. It says so only when it finds nothing else wrong, so
  that verdict passes, unless a law of the block is among what it names: the
  law's proof then proves nothing.
"""
import os
import pathlib
import re
import subprocess
import sys
import tomllib

block = pathlib.Path(sys.argv[1]).resolve()
root = next(p for p in block.parents if (p / "ez.toml").exists())
package = tomllib.loads((root / "ez.toml").read_text())["package"]
name = package.get("publish-as") or package["name"]
own = re.compile(rf"import {re.escape(name)}@[\w.]+/")
here = os.path.relpath(root, block.parent)

# the document: doccmd names the block's file after it, as doccmd_<name>_l<line>_
source = re.match(r"doccmd_(.*)_l\d+_", block.name)[1]
document = next(p for p in block.parent.parent.iterdir()
                if re.sub(r"\W", "_", p.name).lower() == source.lower())


def fail(text):
    sys.exit(f"{document.relative_to(root)}: {text}")


lines = block.read_text().split("\n")
top = next((n for n, line in enumerate(lines) if line.strip()), 0)
seen, moved, in_code = set(), [], False
for n, line in enumerate(lines):
    if line.startswith("import "):
        line = own.sub(f"import {here}/", line)
        what = line.split("#")[0].strip()
        lines[n] = "" if in_code or what in seen else line
        if in_code and what not in seen:
            moved.append(line)
        seen.add(what)
    elif line.strip() and not line.startswith("#"):
        in_code = True
if len(moved) > top:
    fail(f"{len(moved)} imports below line {top + 1} have to move above it, and there is no room")
lines[top - len(moved):top] = moved

# a file of its own: doccmd takes a change to the block's for an edit of the document
run = block.with_name("block.bend")
run.write_text("\n".join(lines))
got = subprocess.run(["bend", run, "--check-only"], capture_output=True, text=True)
said = (got.stdout + got.stderr).strip()
if got.returncode == 0:
    sys.exit(0)

if re.match(r"SOME PROOFS FAIL\nError: \d+ defs? rel(y|ies) on unsafe or foreign code", said):
    laws = {m[1] for line in lines if (m := re.match(r"law ([\w.]+):", line))}
    unproved = laws & set(re.findall(r"[^\s,]+", said))
    if not unproved:
        sys.exit(0)
    fail(f"proved only by unsafe or foreign code: {', '.join(sorted(unproved))}")

fail(said.replace(str(run), str(document.relative_to(root))))
