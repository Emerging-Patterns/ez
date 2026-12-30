# myapp: example Bend 2 project managed with ez
import Base
import ./src/lib.bend as Lib

# print a greeting
def main() -> IO(Unit):  # noqa: L001 IO entry point
  IO.print(Lib.greet("world"))
