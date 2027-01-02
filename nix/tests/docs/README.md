# docs-fixture

A README names a version, and on a release pull request it is one the hub
does not have yet:

```bend
import docs-fixture@9.9.9.0/main.bend as D

def four() -> U32:
  D.double(2)
```

A program that type-checks and reaches an `@unsafe` def:

```bend
import docs-fixture@9.9.9.0/main.bend as D

def main() -> Nat:
  D.spin(0n)
```
