# guarantees for myapp
import Base
import ./src/lib.bend as Lib

# LAW: greet prefixes every name with "hello, "
law greet_prefix:
  for name: String
  {Lib.greet(name) == "hello, " ++ name : String}
