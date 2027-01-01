module

public import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import AoCLib.Basic
public meta import AoCLib.Basic

namespace Y2026.Day11

open Std

inductive Arg where
  | acc
  | lit (n : Int)
deriving BEq, Hashable, Repr

instance : ToString Arg where
  toString arg :=
    match arg with
    | .acc => s!"acc"
    | .lit n => s!"{n}"

def Arg.fetch (self : Arg) (a : Int) : Int :=
  match self with
  | .acc => a
  | .lit n => n

inductive Order where
  | lt (a : Int)
  | gt (a : Int)
deriving BEq, Hashable, Repr

def Order.check (self : Order) (a : Int) : Bool :=
  match self with
  | .lt a1 => a < a1
  | .gt a1 => a > a1

instance : ToString Order where
  toString ord :=
    match ord with
    | .lt a => s!"if acc < {a}"
    | .gt a => s!"if acc > {a}"

inductive Inst where
  | add (a b : Arg) (c : Option Order)
  | sub (a b : Arg) (c : Option Order)
deriving BEq, Hashable, Repr

instance : ToString Inst where
  toString inst :=
    match inst with
    | .add a b none => s!"{a} + {b}"
    | .add a b (some c) => s!"{a} + {b} {c}"
    | .sub a b none => s!"{a} - {b}"
    | .sub a b (some c) => s!"{a} - {b} {c}"

#guard s!"{Inst.add .acc (.lit 42) (some (.lt 8))}" == "acc + 42 if acc < 8"

def Inst.exec (self : Inst) (a : Int) : Int :=
  match self with
  | .add a1 a2 none => a1.fetch a + a2.fetch a
  | .add a1 a2 (some c) => if c.check a then a1.fetch a + a2.fetch a else a
  | .sub a1 a2 none => a1.fetch a - a2.fetch a
  | .sub a1 a2 (some c) => if c.check a then a1.fetch a - a2.fetch a else a

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parse_arg : Parser Arg := do
  ((fun _ ↦ .acc) <$> pstring "acc") <|> ((fun n ↦ .lit n) <$> number_signed)

#guard AoCParser.parse parse_arg "acc" == some .acc
#guard AoCParser.parse parse_arg "-8" == some (.lit (-8))

def parse_condition : Parser Order := do
  let op ← pstring " if acc " *> ((pchar '<') <|> (pchar '>'))
  let arg ← pchar ' ' *> number_signed
  return (if op == '<' then Order.lt else Order.gt) arg

#guard AoCParser.parse parse_condition " if acc > 1055" == some (.gt 1055)

def parse_inst_no_cond : Parser Inst := do
  let arg1 ← pstring "acc = " *> parse_arg
  let op ← pchar ' ' *> (pchar '+' <|> pchar '-')
  let arg2 ← pchar ' ' *> parse_arg
  return (if op == '+' then Inst.add else Inst.sub) arg1 arg2 none

def parse_inst_with_cond : Parser Inst := do
  let arg1 ← pstring "acc = " *> parse_arg
  let op ← pchar ' ' *> (pchar '+' <|> pchar '-')
  let arg2 ← pchar ' ' *> parse_arg
  let cond ← parse_condition
  return (if op == '+' then Inst.add else Inst.sub) arg1 arg2 cond

def parse_inst : Parser Inst := do (attempt parse_inst_with_cond) <|> parse_inst_no_cond

def parse : String → Option (Array Inst) := AoCParser.parse (separated parse_inst eol)

end parser

namespace Part1

def solve (vec : Array Inst) : Int := vec.iter.fold (fun acc inst ↦ inst.exec acc) 2026

end Part1

namespace Part2

/--
We need to keep solutions as a collection of ranges which has or does not have boundaries.
Because the number of solution is very huge.
-/
structure Range where
  /-- Closed lower endpoint -/
  lower : Option Int
  /-- Closed upper endpoint -/
  upper : Option Int
deriving BEq

instance : Inhabited Range where
  default := ⟨none, none⟩

def Range.isSingleton (self : Range) : Bool := self.lower == self.upper && self.lower.isSome

instance : ToString Range where
  toString r := if r.isSingleton then s!"⟨{r.lower.get!}⟩" else s!"⟨{r.lower}, {r.upper}⟩"

def initRange : Range := ⟨some 2026, some 2026⟩

/-- Implementation note: this function relies on strong assumptions about discreteness. -/
instance : Ord Range where
  compare a b :=
    match a.lower, b.lower with
    | none, none => Ordering.eq
    | none, _ => Ordering.lt
    | _, none => Ordering.gt
    | some a, some b => compare a b

/-- preimage of $a' = a + c$ or $a' = -a + c$ -/
def Range.affine (self : Range) (coeff : Int) (c : Int) : Range :=
  -- assert! coeff.natAbs == 1
  match coeff with
  | -1 => Range.mk (self.upper.map (c - ·)) (self.lower.map (c - ·))
  | 1 => Range.mk (self.lower.map (· - c)) (self.upper.map (· - c))
  | _ => panic! "Precondition violation of Range.affine"

#guard (Range.mk (some 7) (some 7)).affine 1 4 == ⟨some 3, some 3⟩
#guard (Range.mk (some 7) (some 7)).affine (-1) 4 == ⟨some (-3), some (-3)⟩

def Range.count (self : Range) : Int := self.upper.getD 0 - self.lower.getD 0 + 1

#guard (Range.mk (some 2) (some 6)).count == 5

/--
divide a range by an `Order` and return `Option failed-side-range × Option holding-side-range`
-/
def Range.divide (self : Range) (cut : Order) : Option Range × Option Range :=
  match self.lower, self.upper, cut with
  | none, none, .lt n => (some { self with lower := some n }, some { self with upper := some n })
  | none, none, .gt n => (some { self with upper := some n }, some { self with lower := some n })
  | none, some c, .lt n =>
    if c ≤ n then
      (none, some self)
    else
      (some { self with lower := n }, some { self with upper := n })
  | none, some c, .gt n =>
    if c ≤ n then
      (some self, none)
    else
      (some { self with upper := n }, some { self with lower := n, upper := c })
  | some c, none, .lt n =>
    if c ≤ n then
      (some { self with lower := c, upper := n }, some { self with lower := n })
    else
      (some self, none)
  | some c, none, .gt n =>
    if c ≤ n then
      (some { self with upper := n }, some { self with lower := n })
    else
      (none, some self)
  | some l, some u, .lt n =>
    match decide (n ≤ l), decide (u < n) with
    | true, _ => (some self, none)
    | _, true => (none, some self)
    | _, _ => (some { self with lower := some n }, some { self with upper := some (n - 1) })
  | some l, some u, .gt n =>
    match decide (n < l), decide (u ≤ n) with
    | true, _ => (none, some self)
    | _, true => (some self, none)
    | _, _ => (some { self with upper := some n }, some { self with lower := some (n + 1) })

#guard (Range.mk (some 1) (some 4)).divide (Order.gt 0) == (none, some ⟨some 1, some 4⟩)
#guard (Range.mk (some 1) (some 4)).divide (Order.lt 2)
  == (some ⟨some 2, some 4⟩, some ⟨some 1, some 1⟩)
#guard (Range.mk (some 1) (some 4)).divide (Order.gt 2)
  == (some ⟨some 1, some 2⟩, some ⟨some 3, some 4⟩)

def Range.nonHoldingSideFor (self : Range) (cut : Order) : Option Range :=
  match self.lower, self.upper, cut with
  | none, none, .lt n => some { self with lower := some n }
  | none, none, .gt n => some { self with upper := some n }
  | none, some c, .lt n =>
    if c ≤ n then
      none
    else
      some { self with lower := n }
  | none, some c, .gt n =>
    if c ≤ n then
      some self
    else
      some { self with upper := n }
  | some c, none, .lt n =>
    if c ≤ n then
      some { self with lower := c, upper := n }
    else
      some self
  | some c, none, .gt n =>
    if c ≤ n then
      some { self with upper := n }
    else
      none
  | some l, some u, .lt n =>
    match decide (n ≤ l), decide (u < n) with
    | true, _ => some self
    | _, true => none
    | _, _ => some { self with lower := some n }
  | some l, some u, .gt n =>
    match decide (n < l), decide (u ≤ n) with
    | true, _ => none
    | _, true => some self
    | _, _ => some { self with upper := some n }

def Range.holdingSideFor (self : Range) (cut : Order) : Option Range :=
  match self.lower, self.upper, cut with
  | none, none, .lt n => some { self with upper := some n }
  | none, none, .gt n => some { self with lower := some n }
  | none, some c, .lt n =>
    if c ≤ n then
      some self
    else
      some { self with upper := n }
  | none, some c, .gt n =>
    if c ≤ n then
      none
    else
      some { self with lower := n, upper := c }
  | some c, none, .lt n =>
    if c ≤ n then
      some { self with lower := n }
    else
      none
  | some c, none, .gt n =>
    if c ≤ n then
      some { self with lower := n }
    else
      some self
  | some l, some u, .lt n =>
    match decide (n ≤ l), decide (u < n) with
    | true, _ => none
    | _, true => some self
    | _, _ => some { self with upper := some (n - 1) }
  | some l, some u, .gt n =>
    match decide (n < l), decide (u ≤ n) with
    | true, _ => some self
    | _, true => none
    | _, _ => some { self with lower := some (n + 1) }

def merge (a b : Range) : Option Range := Id.run do
  assert! compare a b ≠ Ordering.gt
  let some e := a.upper
    | return none
  let some s := b.lower
    | return none
  if e + 1 == s then
    some (Range.mk a.lower b.upper)
  -- else if e + 1 > s then
  --   panic "continuous conjecture does not hold"
  else
    none

def mergeRanges (rs : Array Range) : Array Range :=
  if h : rs.size < 2 then
    rs
  else
    let a := rs[0]'(by grind)
    let b := rs[1]'(by grind)
    if let some m := merge a b then
      mergeRanges (#[m].append (rs.drop 2))
    else
      #[a].append (mergeRanges (rs.drop 1))

def normalize (rs : Array Range) : Array Range := rs.qsortOrd |> mergeRanges

-- #eval #[some 1, none, some 3].flatMap (·.toArray)

def _root_.Y2026.Day11.Inst.preimage (self : Inst) (set : Array Range) : Array Range :=
  -- assert! set.size < 1_000_000
  let shift (coef diff : Int) : Array Range := set.map (fun r ↦ r.affine coef diff) |> normalize
  let branch (coef diff : Int) (c : Order) : Array Range :=
    set.flatMap (fun r ↦
        #[r.nonHoldingSideFor c, r.affine coef diff |>.holdingSideFor c].flatMap (·.toArray))
      |> normalize
  match self with
  | .add .acc (.lit n) none => shift 1 n
  | .add .acc (.lit n) (some c) => branch 1 n c
  | .add (.lit n) .acc none => shift 1 n
  | .add (.lit n) .acc (some c) => branch 1 n c
  | .sub .acc (.lit n) none => shift 1 (-n)
  | .sub .acc (.lit n) (some c) => branch 1 (-n) c
  | .sub (.lit n) .acc none => shift (-1) n
  | .sub (.lit n) .acc (some c) => branch (-1) n c
  | _ => panic "impossible Inst application"

#guard (Inst.sub .acc (.lit 4) (some (Order.gt 10))).preimage #[⟨some 7, some 7⟩]
  == #[⟨some 7, some 7⟩, ⟨some 11, some 11⟩]

def solve (vec : Array Inst) : Int :=
  vec.reverse.iter.fold (fun acc inst ↦ inst.preimage acc) #[initRange] |>.map (·.count) |>.sum

end Part2

public def solve := AocProblem.config 2026 11 parser.parse Part1.solve Part2.solve

end Y2026.Day11
