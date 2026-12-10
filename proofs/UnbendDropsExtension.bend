# proofs of laws/UnbendDropsExtension.bend
import Base
import ../src/check/eq.bend as Eq
import ../laws/UnbendDropsExtension.bend as Laws
import ./lemmas/NatSubSelf.bend as M1

# LAW: taking as many characters as a prefix has leaves the prefix
law take_prefix:
  for +p: String
  for +s: String
  {String.take(String.append(p, s), String.length(p)) == p : String}

def take_prefix(p, s):
  match p:
    case SNil{}:
      match s:
        case SNil{}:
          {==}
        case SCon{_h, _t}:
          {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, x => SCon{h, x},
        String.take(String.append(t, s), String.length(t)), t,
        take_prefix(t, s))

# LAW: length adds over a concatenation
law length_append:
  for a: String
  for +b: String
  {String.length(String.append(a, b))
    == Nat.add(String.length(a), String.length(b)) : Nat}

def length_append(a, b):
  match a:
    case SNil{}:
      {==}
    case SCon{_h, +t}:
      Equal.cong(Nat, Nat, n => 1n+n,
        String.length(String.append(t, b)),
        Nat.add(String.length(t), String.length(b)),
        length_append(t, b))

# LAW: subtracting zero leaves the number
law sub_zero:
  for n: Nat
  {Nat.sub(n, 0n) == n : Nat}

def sub_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+_p:
      {==}

# LAW: adding a successor on the right is a successor
law add_succ_right:
  for n: Nat
  for +m: Nat
  {Nat.add(n, 1n+m) == 1n+Nat.add(n, m) : Nat}

def add_succ_right(n, m):
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(p, 1n+m), 1n+Nat.add(p, m), add_succ_right(p, m))

# LAW: subtracting from one more than `n+m` peels the same as subtracting
# from `n+m`, plus one. Used to carry a successor across `add_sub`.
law sub_add_succ:
  for +p: Nat
  for +m: Nat
  {Nat.sub(1n+Nat.add(p, m), m) == 1n+Nat.sub(Nat.add(p, m), m) : Nat}

def sub_add_succ(p, m):
  match m:
    case 0n:
      Equal.cong(Nat, Nat, k => 1n+k,
        Nat.add(p, 0n), Nat.sub(Nat.add(p, 0n), 0n),
        Equal.sym(Nat, Nat.sub(Nat.add(p, 0n), 0n), Nat.add(p, 0n),
          sub_zero(Nat.add(p, 0n))))
    case 1n+q:
      Equal.trans(Nat,
        Nat.sub(Nat.add(p, 1n+q), q),
        Nat.sub(1n+Nat.add(p, q), q),
        1n+Nat.sub(Nat.add(p, 1n+q), 1n+q),
        Equal.cong(Nat, Nat, k => Nat.sub(k, q),
          Nat.add(p, 1n+q), 1n+Nat.add(p, q), add_succ_right(p, q)),
        Equal.trans(Nat,
          Nat.sub(1n+Nat.add(p, q), q),
          1n+Nat.sub(Nat.add(p, q), q),
          1n+Nat.sub(Nat.add(p, 1n+q), 1n+q),
          sub_add_succ(p, q),
          Equal.cong(Nat, Nat, k => 1n+k,
            Nat.sub(Nat.add(p, q), q),
            Nat.sub(Nat.add(p, 1n+q), 1n+q),
            Equal.sym(Nat, Nat.sub(Nat.add(p, 1n+q), 1n+q),
              Nat.sub(Nat.add(p, q), q),
              Equal.trans(Nat,
                Nat.sub(Nat.add(p, 1n+q), 1n+q),
                Nat.sub(1n+Nat.add(p, q), 1n+q),
                Nat.sub(Nat.add(p, q), q),
                Equal.cong(Nat, Nat, k => Nat.sub(k, 1n+q),
                  Nat.add(p, 1n+q), 1n+Nat.add(p, q),
                  add_succ_right(p, q)),
                {==})))))

# LAW: adding a number and taking it off leaves the first
law add_sub:
  for +n: Nat
  for +m: Nat
  {Nat.sub(Nat.add(n, m), m) == n : Nat}

def add_sub(n, m):
  match n:
    case 0n:
      M1.sub_self(m)
    case 1n+p:
      Equal.trans(Nat,
        Nat.sub(1n+Nat.add(p, m), m),
        1n+Nat.sub(Nat.add(p, m), m),
        1n+p,
        sub_add_succ(p, m),
        Equal.cong(Nat, Nat, k => 1n+k,
          Nat.sub(Nat.add(p, m), m), p, add_sub(p, m)))

# LAW: counting a string's chars on from a start adds them to it
law ends_len:
  for +s: String
  for +n: Nat
  {String.ends_with.len(s, n) == Nat.add(String.length(s), n) : Nat}

def ends_len(s, n):
  match s:
    case SNil{}:
      {==}
    case SCon{_h, +t}:
      Equal.trans(Nat,
        String.ends_with.len(t, 1n+n),
        Nat.add(String.length(t), 1n+n),
        1n+Nat.add(String.length(t), n),
        ends_len(t, 1n+n),
        add_succ_right(String.length(t), n))

# LAW: adding zero on the right leaves the number
law add_zero_right:
  for +m: Nat
  {Nat.add(m, 0n) == m : Nat}

def add_zero_right(m):
  match m:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero_right(p))

# LAW: dropping as many characters as a prefix has leaves what follows it
law drop_prefix:
  for +p: String
  for +s: String
  {String.drop(String.append(p, s), String.length(p)) == s : String}

def drop_prefix(p, s):
  match p:
    case SNil{}:
      match s:
        case SNil{}:
          {==}
        case SCon{_h, _t}:
          {==}
    case SCon{_h, +t}:
      drop_prefix(t, s)

# LAW: a string with `.bend` glued on ends with `.bend`
law ends_bend:
  for +p: String
  {String.ends_with(p ++ ".bend", ".bend") == True{} : Bool}

# the count of what is in front of the suffix is the prefix's length, so the
# drop leaves the suffix, which equals itself
def ends_bend(p):
  Equal.trans(Bool,
    String.eq(String.drop(p ++ ".bend",
      Nat.sub(String.ends_with.len(p ++ ".bend", 0n),
        String.ends_with.len(".bend", 0n))), ".bend"),
    String.eq(String.drop(p ++ ".bend", String.length(p)), ".bend"),
    True{},
    Equal.cong(Nat, Bool,
      n => String.eq(String.drop(p ++ ".bend", n), ".bend"),
      Nat.sub(String.ends_with.len(p ++ ".bend", 0n),
        String.ends_with.len(".bend", 0n)),
      String.length(p),
      Equal.trans(Nat,
        Nat.sub(String.ends_with.len(p ++ ".bend", 0n),
          String.ends_with.len(".bend", 0n)),
        Nat.sub(Nat.add(String.length(p), String.length(".bend")),
          String.length(".bend")),
        String.length(p),
        Equal.cong(Nat, Nat, n => Nat.sub(n, String.length(".bend")),
          String.ends_with.len(p ++ ".bend", 0n),
          Nat.add(String.length(p), String.length(".bend")),
          Equal.trans(Nat,
            String.ends_with.len(p ++ ".bend", 0n),
            String.length(p ++ ".bend"),
            Nat.add(String.length(p), String.length(".bend")),
            Equal.trans(Nat,
              String.ends_with.len(p ++ ".bend", 0n),
              Nat.add(String.length(p ++ ".bend"), 0n),
              String.length(p ++ ".bend"),
              ends_len(p ++ ".bend", 0n),
              add_zero_right(String.length(p ++ ".bend"))),
            length_append(p, ".bend"))),
        add_sub(String.length(p), String.length(".bend")))),
    Equal.trans(Bool,
      String.eq(String.drop(p ++ ".bend", String.length(p)), ".bend"),
      String.eq(".bend", ".bend"),
      True{},
      Equal.cong(String, Bool, x => String.eq(x, ".bend"),
        String.drop(p ++ ".bend", String.length(p)), ".bend",
        drop_prefix(p, ".bend")),
      Eq.string_eq_self(".bend")))

def Laws.unbend_ext(p):
  Equal.trans(String,
    Bool.pick(String, String.ends_with(p ++ ".bend", ".bend"),
      String.take(p ++ ".bend", Nat.sub(String.length(p ++ ".bend"), 5n)),
      p ++ ".bend"),
    Bool.pick(String, True{},
      String.take(p ++ ".bend", Nat.sub(String.length(p ++ ".bend"), 5n)),
      p ++ ".bend"),
    p,
    Equal.cong(Bool, String,
      x => Bool.pick(String, x,
        String.take(p ++ ".bend", Nat.sub(String.length(p ++ ".bend"), 5n)),
        p ++ ".bend"),
      String.ends_with(p ++ ".bend", ".bend"), True{}, ends_bend(p)),
    Equal.trans(String,
      String.take(p ++ ".bend", Nat.sub(String.length(p ++ ".bend"), 5n)),
      String.take(p ++ ".bend", String.length(p)),
      p,
      Equal.cong(Nat, String, n => String.take(p ++ ".bend", n),
        Nat.sub(String.length(p ++ ".bend"), 5n), String.length(p),
        Equal.trans(Nat,
          Nat.sub(String.length(String.append(p, ".bend")), 5n),
          Nat.sub(String.length(String.append(p, ".bend")),
            String.length(".bend")),
          String.length(p),
          Equal.cong(Nat, Nat,
            n => Nat.sub(String.length(String.append(p, ".bend")), n),
            5n, String.length(".bend"), {==}),
          Equal.trans(Nat,
            Nat.sub(String.length(String.append(p, ".bend")),
              String.length(".bend")),
            Nat.sub(Nat.add(String.length(p), String.length(".bend")),
              String.length(".bend")),
            String.length(p),
            Equal.cong(Nat, Nat, n => Nat.sub(n, String.length(".bend")),
              String.length(String.append(p, ".bend")),
              Nat.add(String.length(p), String.length(".bend")),
              length_append(p, ".bend")),
            add_sub(String.length(p), String.length(".bend"))))),
      take_prefix(p, ".bend")))
