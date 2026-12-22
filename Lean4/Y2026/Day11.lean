module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
-- public import «AoC».Vec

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
  lowerInclusive : Option Int
  upperExclusive : Option Int
deriving BEq

instance : Inhabited Range where
  default := ⟨none, none⟩

instance : ToString Range where
  toString r := s!"⟨{r.lowerInclusive}, {r.upperExclusive}⟩"

def initRange : Range := ⟨some 2026, some 2026⟩

/-- Implementation note: this function relies on strong assumptions about discreteness. -/
instance : Ord Range where
  compare a b :=
    match a.lowerInclusive, b.lowerInclusive with
    | none, none => Ordering.eq
    | none, _ => Ordering.lt
    | _, none => Ordering.gt
    | some a, some b => compare a b

/-- preimage of $a' = a + c$ or $a' = a + (-c)$ -/
def Range.affine (self : Range) (coeff : Int) (c : Int) : Range :=
  assert! coeff.natAbs == 1
  match coeff with
  | -1 => Range.mk (self.upperExclusive.map (c - ·)) (self.lowerInclusive.map (c - ·))
  | 1 => Range.mk (self.lowerInclusive.map (· - c)) (self.upperExclusive.map (· - c))
  | _ => panic! "Precondition violation of Range.affine"

/--
divide a range by an `Order` and return `Option failed-side-range × Option holding-side-range`
-/
def Range.divide (self : Range) (cut : Order) : Option Range × Option Range :=
  match self.lowerInclusive, self.upperExclusive, cut with
  | none, none, .lt n =>
    (some { self with lowerInclusive := some n }, some { self with upperExclusive := some n })
  | none, none, .gt n =>
    (some { self with upperExclusive := some n }, some { self with lowerInclusive := some n })
  | none, some c, .lt n =>
    if c ≤ n then
      (none, some self)
    else
      (some { self with lowerInclusive := n }, some { self with upperExclusive := n })
  | none, some c, .gt n =>
    if c ≤ n then
      (some self, none)
    else (
      some { self with upperExclusive := n },
      some { self with lowerInclusive := n, upperExclusive := c }
    )
  | some c, none, .lt n =>
    if c ≤ n then (
      some { self with lowerInclusive := c, upperExclusive := n },
      some { self with lowerInclusive := n }
    )
    else
      (some self, none)
  | some c, none, .gt n =>
    if c ≤ n then
      (some { self with upperExclusive := n }, some { self with lowerInclusive := n })
    else
      (none, some self)
  | some l, some u, .lt n =>
    match compare l n, compare n u with
    | Ordering.gt, _ => (some self, none)
    | _, Ordering.lt => (none, none) -- FIXME: divide
    | _, _ => (none, some self)
  | some l, some u, .gt n =>
    match compare l n, compare n u with
    | Ordering.gt, _ => (none, some self)
    | _, Ordering.lt => (none, none) -- FIXME: divide
    | _, _ => (some self, none)

#guard (Range.mk (some 1) (some 4)).divide (Order.gt 0) == (none, (some (⟨some 1, some 4⟩)))

def merge (a b : Range) : Option Range := Id.run do
  assert! compare a b ≠ Ordering.gt
  let some e := a.upperExclusive
    | return none
  let some s := b.lowerInclusive
    | return none
  if e + 1 == s then
    some (Range.mk a.lowerInclusive b.upperExclusive)
  else
    none

def mergeRanges (rs : Array Range) : Array Range :=
  if h : rs.size < 2 then
    rs
  else
    let a := rs[0]'(by grind)
    let b := rs[1]'(by grind)
    if let some m := merge a b then
      #[m].append (mergeRanges (rs.drop 2))
    else
      #[a].append (mergeRanges (rs.drop 1))

def normalize (rs : Array Range) : Array Range := rs.qsortOrd |> mergeRanges

def _root_.Y2026.Day11.Inst.preimage (self : Inst) (set : Array Range) : Array Range :=
  assert! set.size < 50_000_000
  match self with
  | .add .acc (.lit n) none => set.map (fun r ↦ r.affine 1 (-n)) |> normalize
  | .add .acc (.lit n) (some _c) =>
    set.map (fun r ↦ (r, r.affine 1 (-n))) |>.flatMap (fun p ↦ #[p.fst]) |> normalize
  -- |>.flatMap (fun a ↦
  --   (if ! c.check a.fst then #[a.fst] else #[]) ++ (if c.check a.snd then #[a.snd] else #[]))
  | .add (.lit n) .acc none =>
    set.map (fun r ↦ r.affine 1 (-n)) |> normalize
  | .add (.lit n) .acc (some _c) =>
    set.map (fun r ↦ (r, r.affine 1 (-n))) |>.flatMap (fun p ↦ #[p.fst]) |> normalize
  --   |>.flatMap (fun a ↦
  --     (if ! c.check a.fst then #[a.fst] else #[]) ++ (if c.check a.snd then #[a.snd] else #[]))
  | .sub .acc (.lit n) none =>
    set.map (fun r ↦ r.affine 1 n) |> normalize
  | .sub .acc (.lit n) (some _c) =>
    set.map (fun r ↦ (r, r.affine 1 n)) |>.flatMap (fun p ↦ #[p.fst]) |> normalize
  --   |>.flatMap (fun a ↦
  --     (if ! c.check a.fst then #[a.fst] else #[]) ++ (if c.check a.snd then #[a.snd] else #[]))
  | .sub (.lit n) .acc none =>
    set.map (fun r ↦ r.affine (-1) n) |> normalize
  | .sub (.lit n) .acc (some _c) =>
    set.map (fun r ↦ (r, r.affine (-1) n)) |>.flatMap (fun p ↦ #[p.fst]) |> normalize
  --   |>.flatMap (fun a ↦
  --     (if ! c.check a.fst then #[a.fst] else #[]) ++ (if c.check a.snd then #[a.snd] else #[]))
  | _ => set

-- #guard (Inst.Sub Arg.Acc (Arg.Lit 4) (some (Order.GT 10))).preimage #[7] == #[7, 11]

def solve (vec : Array Inst) : Int :=
  vec.reverse.iter.fold (fun acc inst ↦ inst.preimage acc) #[initRange] |>.size

end Part2

public def solve := AocProblem.config 2026 11 parser.parse Part1.solve Part2.solve

end Y2026.Day11
