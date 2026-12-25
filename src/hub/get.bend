# hub/get: a file fetched from the hub over ezhttp, or read off the disk for a
# `file:` url, and judged by hub/hub against the hash that names it. The GET
# lives apart from the judging because ezhttp reaches foreign code, and bend
# 2.0.32 fails a proof whose imports reach foreign code, so a law may import
# hub/hub but never this.
#
# Trusted, not proved: HTTP framing and URL parsing are correct. Framing is
# proved in ezhttp v0.14.0, the rev ez.toml pins; ez's gate does not
# re-check it. ez's GET rests on ezhttp's laws/RequestLineAndHost.bend,
# laws/ResponseCompleteByFraming.bend, laws/ReadsJudgedByCount.bend,
# laws/ExchangeCarriesMethod.bend and laws/InterimResponsesSkipped.bend (the
# request it writes, when a response is complete, and reading it by the GET
# method), with what ezhttp trusts of the wire effect and the read loop
# (trusted in ezhttp's src/wire.bend and src/client.bend); ezhttp has no law
# for `parse_url` itself, so URL parsing stays trusted here. ez imports its
# interface, `main.bend`, and `src/client.bend` and `src/url.bend` for the
# two types whose constructors this file matches, which `main.bend` names
# but does not define.
import Base
import ezhttp@0.26.0.0/main.bend as Http
import ezhttp@0.26.0.0/src/client.bend as Client
import ezhttp@0.26.0.0/src/url.bend as Url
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

# a url asked for once, each step of it bounded by a wait in milliseconds
def get.once(+url: String, +ms: U32) -> IO(Bool & String):
  do IO<Bool & String>:
    r : Client.Response <- Http.http.get_opts(url, [], ms, False{})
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

# a url fetched over a socket. The hub now and then takes a connection and
# never answers on it, while the next one is answered at once. So the first
# try waits ten seconds, and one that ran out of time is made once more, with
# the minute a slow line may need. Asking twice is safe: a GET changes nothing.
def get.http(+url: String) -> IO(String):
  do IO<String>:
    first : Bool & String <- get.once(url, 10000)
    get.late(first, _u => get.once(url, 60000))

# a file url read off the disk
def get.file(+path: String) -> IO(String):
  do IO<String>:
    m : Maybe<&2, String> <- F.read(path)
    return Hub.get.file.got(m, path)

# a url whose scheme decides where the body comes from
def get.scheme(file: Bool, url: String, path: String) -> IO(String):
  match file:
    case True{}:
      get.file(path)
    case False{}:
      get.http(url)

# a url that came apart, or the reason it did not
def get.loc(loc: Url.Loc, url: String) -> IO(String):
  match loc:
    case Url.Bad{why}:
      IO.pure(String, "22\n" ++ why)
    case Url.Loc{+scheme, _host, _port, path}:
      get.scheme(String.eq(scheme, "file"), url, path)

# the body at a url: "0" and the body, or a status and the reason
def get(+url: String) -> IO(String):  # noqa: L001 IO: fetches over HTTP
  get.loc(Http.parse_url(url), url)

# the file at a url, accepted only when it hashes to `want`
def fetch(+url: String, want: String) -> IO(Hub.Got):  # noqa: L001 IO: fetches over HTTP
  do IO<Hub.Got>:
    +out : String <- get(url)
    return Hub.judge(R.ok(out), Hub.matches(want, R.text(out)), url, R.text(out))

# a line for requests to wait in, with room for eight. A package is a dozen or
# more small files and most of a request is the wait, so they go side by side,
# but never more than that many at a time.
def fetch.line() -> IO(Chan(Unit)):
  Chan.new(Unit, 8)

# the same file, once there is room in the line for its request. A place in
# the line is taken by a send, which waits while the line is full.
def fetch.in(+slots: Chan(Unit), +url: String, want: String) -> IO(Hub.Got):
  do IO<Hub.Got>:
    _in : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, slots, Unit{})
    got : Hub.Got <- fetch(url, want)
    _out : Maybe<&1, Unit> <- Chan.recv(Unit, slots)
    return got
