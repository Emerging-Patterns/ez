# Reference

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import docs-fixture@X.Y.Z.0/main.bend as D
-->

```bend
# eight(1) is 8
def eight(n: U32) -> U32:
  D.double(D.double(D.double(n)))
```

<!--- invisible-code-block: bend
law eight_of_one:
  {eight(1) == 8 : U32}
def eight_of_one():
  {==}
-->

A later block of the group, with an import of its own:

```bend
import docs-fixture@X.Y.Z.0/main.bend as E

def sixteen(n: U32) -> U32:
  E.double(eight(n))
```

<!--- group doccmd[all]: end -->

A shape, not a program:

<!--- skip doccmd[all]: next -->

```bend
D.double(...)
```
