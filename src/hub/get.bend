# hub/get: a file fetched from the hub over ezhttp, or read off the disk for a
# `file:` url, and judged by hub/hub against the hash that names it. The GET
# lives apart from the judging because ezhttp reaches foreign code, and bend
# 2.0.32 fails a proof whose imports reach foreign code, so a law may import
# hub/hub but never this.
#
# Trusted, not proved: HTTP framing and URL parsing are correct. Framing is
# proved in the ezhttp ez.toml asks for; ez's gate does not re-check it. ez's
# GET rests on ezhttp's laws/RequestLineAndHost.bend,
# laws/ResponseCompleteByFraming.bend, laws/ReadsJudgedByCount.bend,
# laws/ExchangeCarriesMethod.bend and laws/InterimResponsesSkipped.bend (the
# request it writes, when a response is complete, and reading it by the GET
# method). One over a connection kept from an earlier GET rests on
# laws/KeptGetIsAGet.bend, laws/KeptConnectionIsOneServers.bend,
# laws/KeptOnlyWhenReadExactly.bend and laws/KeptRequestAskedAgainOnce.bend
# as well. With them comes what ezhttp trusts of the wire effect, the read
# loop and the pool (its src/wire.bend, src/client.bend and src/pool.bend).
# Whatever a connection brings, a file is still taken only when it hashes to
# what was asked for. ezhttp has no law for `parse_url` itself, so URL
# parsing stays trusted here. ez imports its interface, `main.bend`, and
# `src/client.bend`, `src/url.bend` and `src/pool.bend` for the types this
# file names, which `main.bend` uses but does not define.
import Base
import ezhttp@0.29.0.0/main.bend as Http
import ezhttp@0.29.0.0/src/client.bend as Client
import ezhttp@0.29.0.0/src/url.bend as Url
import ezhttp@0.29.0.0/src/pool.bend as Pool
import snap@1.6.0.0/main.bend as R
import ../io/file.bend as F
import ./hub.bend as Hub

# what ezhttp answered, and whether it ran out of time. It folds a socket that
# would not open and a reply that came apart into one Err, so both are 6.
def get.reply(response: Client.Response) -> Bool & String:
  match response:
    case Client.Err{+why}:
      (Http.http.timed_out(Client.Err{why}), "6\n" ++ why)
    case Client.Response{+status, _headers, _reason, bytes}:
      (False{}, Hub.get.status(U32.is_eq(status, 200), status, Http.body_text(bytes)))

# a url asked for once over a connection of its own, each step of it bounded
# by a wait in milliseconds
def get.once(+url: String, +ms: U32) -> IO(Bool & String):
  do IO<Bool & String>:
    r : Client.Response <- Http.http.get_opts(url, [], ms, False{})
    return get.reply(r)

# the same over a connection the pool kept open, when one is waiting
def get.pooled(pool: Pool.Pool, +url: String, +ms: U32) -> IO(Bool & String):
  do IO<Bool & String>:
    r : Client.Response <- Http.http.pool_get(pool, url, [], ms)
    return get.reply(r)

# an answer that ran out of time asked for again, and any other as it is
def get.late(got: Bool & String, again: Unit -> IO(Bool & String)) -> IO(String):
  (late, text) = got
  match late:
    case True{}:
      do IO<String>:
        r : Bool & String <- again(Unit{})
        return Pair.snd(Bool, String, r)
    case False{}:
      IO.pure(String, text)

# a url fetched over a socket, by its first try. The hub now and then takes a
# connection and never answers on it, while the next one is answered at once.
# So the first try waits ten seconds, and one that ran out of time is made
# once more, with the minute a slow line may need, and over a connection of
# its own, since a kept one may be as silent. Asking twice is safe: a GET
# changes nothing.
def get.http(first: IO(Bool & String), +url: String) -> IO(String):
  do IO<String>:
    got : Bool & String <- first
    get.late(got, _u => get.once(url, 60000))

# how long the first try waits, in milliseconds
def get.wait() -> U32:
  10000

# a file url read off the disk
def get.file(+path: String) -> IO(String):
  do IO<String>:
    m : Maybe<&2, String> <- F.read(path)
    return Hub.get.file.got(m, path)

# a url whose scheme decides where the body comes from
def get.scheme(file: Bool, first: IO(Bool & String), url: String, path: String) -> IO(String):
  match file:
    case True{}:
      get.file(path)
    case False{}:
      get.http(first, url)

# a url that came apart, or the reason it did not
def get.loc(loc: Url.Loc, first: IO(Bool & String), url: String) -> IO(String):
  match loc:
    case Url.Bad{why}:
      IO.pure(String, "22\n" ++ why)
    case Url.Loc{+scheme, _host, _port, path}:
      get.scheme(String.eq(scheme, "file"), first, url, path)

# the body at a url: "0" and the body, or a status and the reason
def get(+url: String) -> IO(String):  # noqa: L001 IO: fetches over HTTP
  get.loc(Http.parse_url(url), get.once(url, get.wait()), url)

# the file at a url, asked for over the pool's connections and accepted only
# when it hashes to `want`
def fetch.file(pool: Pool.Pool, +url: String, want: String) -> IO(Hub.Got):
  do IO<Hub.Got>:
    +out : String <- get.loc(Http.parse_url(url), get.pooled(pool, url, get.wait()), url)
    return Hub.judge(R.ok(out), Hub.matches(want, R.text(out)), url, R.text(out))

# a line for requests to wait in, with room for eight, and the connections
# they leave open for the next. A package is a dozen or more small files and
# most of a request is the wait, so they go side by side, but never more than
# that many at a time. Most of the wait is making the connection, so a command
# has one line for all it asks.
type Line is Data:  # noqa: L001 holds a channel and a pool of sockets, which no law reaches
  Line{slots: Chan(Unit), pool: Pool.Pool}

# a line nobody waits in yet
def fetch.line() -> IO(Line):
  do IO<Line>:
    slots : Chan(Unit) <- Chan.new(Unit, 8)
    pool : Pool.Pool <- Http.http.pool(8)
    return Line{slots, pool}

# the file at a url, once there is room in the line for its request. A place
# in the line is taken by a send, which waits while the line is full.
def fetch.in(line: Line, +url: String, want: String) -> IO(Hub.Got):
  Line{+slots, pool} = line
  do IO<Hub.Got>:
    _in : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, slots, Unit{})
    got : Hub.Got <- fetch.file(pool, url, want)
    _out : Maybe<&1, Unit> <- Chan.recv(Unit, slots)
    return got
