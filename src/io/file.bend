# io/file: a whole file read or written in one call. Base gives an open handle
# and chunked reads; this is the loop over them.
import Base

# older chunks in front of a text, the newest of them first
def slurp.join(older: List<&2, String>, text: String) -> String:
  match older:
    case []:
      text
    case h <> t:
      slurp.join(t, h ++ text)

# the text of a file's chunks, gathered newest first. The last chunk is the
# text's own end and is not copied, so a file read in one is not copied at all.
def slurp.text(acc: List<&2, String>) -> String:
  match acc:
    case []:
      ""
    case h <> t:
      slurp.join(t, h)

# the handle closed, and whatever was gathered. The chunks are gathered
# newest first, so each read is one prepend, and put in order once here.
def slurp.end(file: File, acc: List<&2, String>) -> IO(String):
  do IO<String>:
    File.close(file)
    return slurp.text(acc)

# an empty chunk means the end of the file
def slurp.cut(
  chunk: String,
  file: File,
  acc: List<&2, String>,
  rest: File -> List<&2, String> -> IO(String)
) -> IO(String):
  match chunk:
    case SNil{}:
      slurp.end(file, acc)
    case SCon{c, t}:
      rest(file, SCon{c, t} <> acc)

# a failed read ends the file as surely as an empty one
def slurp.more(
  res: Result<&1, &1, U32 & String, String>,
  file: File,
  acc: List<&2, String>,
  rest: File -> List<&2, String> -> IO(String)
) -> IO(String):
  match res:
    case Fail{_e}:
      slurp.end(file, acc)
    case Done{chunk}:
      slurp.cut(chunk, file, acc, rest)

# the handle comes back paired with what it read
def slurp.next(
  got: File & Result<&1, &1, U32 & String, String>,
  acc: List<&2, String>,
  rest: File -> List<&2, String> -> IO(String)
) -> IO(String):
  (file, r) = got
  slurp.more(r, file, acc, rest)

# the whole file, read in chunks until one is empty, or the fuel is
def slurp(fuel: Nat, file: File, acc: List<&2, String>) -> IO(String):
  match fuel:
    case 0n:
      slurp.end(file, acc)
    case 1n+f:
      do IO<String>:
        got : File & Result<&1, &1, U32 & String, String> <- File.read(file, 65536)
        slurp.next(got, acc, fl => a => slurp(f, fl, a))

# the reads a file with no size to go by may take: a pipe, a device or a
# /proc file reports 0 bytes and a file past 4 GiB fails to report, so these
# are read until they end, up to 100000 reads of 64 KiB, past any file ez reads
def unsized() -> Nat:
  100000n

# a size of 0 is no size to go by; any other is read to
def reads.given(none: Bool, bytes: U32) -> Nat:
  match none:
    case True{}:
      unsized()
    case False{}:
      U32.to_nat(U32.add(U32.div(bytes, 65536), 2))

# the reads a file of this many bytes takes: one for every 64 KiB, one for
# the part past the last whole 64 KiB, and one to spare for a short read
def reads(+bytes: U32) -> Nat:
  reads.given(U32.is_zero(bytes), bytes)

# the reads the size the host reported allows
def reads.of(res: Result<&1, &1, U32 & String, U32>) -> Nat:
  match res:
    case Fail{_e}:
      unsized()
    case Done{bytes}:
      reads(bytes)

# a file read whole, with fuel enough for the size it reported
def read.sized(got: File & Result<&1, &1, U32 & String, U32>) -> IO(String):
  (file, r) = got
  slurp(reads.of(r), file, [])

# what an opened file holds, or nothing when it would not open
def read.opened(res: Result<&1, &1, U32 & String, File>) -> IO(Maybe<&2, String>):
  match res:
    case Fail{_e}:
      IO.pure(Maybe<&2, String>, None{})
    case Done{file}:
      do IO<Maybe<&2, String>>:
        got : File & Result<&1, &1, U32 & String, U32> <- File.size(file)
        text : String <- read.sized(got)
        return Some{text}

# a file's text, or None when it cannot be opened
def read(path: String) -> IO(Maybe<&2, String>):  # noqa: L001 IO: the file effect
  do IO<Maybe<&2, String>>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    read.opened(r)

# what one read answered, and nothing when it failed
def front.read(res: Result<&1, &1, U32 & String, String>) -> String:
  match res:
    case Fail{_e}:
      ""
    case Done{text}:
      text

# what one read of an opened file answered, and the file shut
def front.got(got: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (file, r) = got
  do IO<String>:
    File.close(file)
    return front.read(r)

def front.opened(res: Result<&1, &1, U32 & String, File>, bytes: U32) -> IO(String):
  match res:
    case Fail{_e}:
      IO.pure(String, "")
    case Done{file}:
      do IO<String>:
        got : File & Result<&1, &1, U32 & String, String> <- File.read(file, bytes)
        front.got(got)

# the text of a file's first bytes, "" when it cannot be read. A character
# the cut falls in is read as U+FFFD.
def front(path: String, bytes: U32) -> IO(String):  # noqa: L001 IO: the file effect
  do IO<String>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    front.opened(r, bytes)

# whether a write reported success
def write.ok(res: Result<&1, &1, U32 & String, Unit>) -> Bool:
  match res:
    case Fail{_e}:
      False{}
    case Done{_u}:
      True{}

# a write's outcome, once the handle is shut
def write.done(written: File & Result<&1, &1, U32 & String, Unit>) -> IO(Bool):
  (file, r) = written
  do IO<Bool>:
    File.close(file)
    return write.ok(r)

# the text written to an opened file
def write.opened(res: Result<&1, &1, U32 & String, File>, text: String) -> IO(Bool):
  match res:
    case Fail{_e}:
      IO.pure(Bool, False{})
    case Done{file}:
      do IO<Bool>:
        w : File & Result<&1, &1, U32 & String, Unit> <- File.write(file, text)
        write.done(w)

# a file replaced with this text; False when it could not be written
def write(path: String, text: String) -> IO(Bool):  # noqa: L001 IO: the file effect
  do IO<Bool>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
    write.opened(r, text)

# a file's text, or "" when there is none
def text_of(got: Maybe<&2, String>) -> String:
  match got:
    case None{}:
      ""
    case Some{s}:
      s
