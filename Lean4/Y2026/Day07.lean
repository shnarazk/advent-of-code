module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
-- public import «AoC».Vec
public import LPVerify

namespace Y2026.Day07

open Std
open LP LP.Verify

inductive Desc where
  | at (n : String) (i j : Int)
  | from (n : String) (i j : Int) (a : String)
  | between (n a b : String)

instance : ToString Desc where
  toString s :=
    match s with
    | Desc.at n i j => s!"({n} at {i} {j})"
    | Desc.from n i j a => s!"({n} is {i} {j} from {a})"
    | Desc.between n a b => s!"({n} between {a} and {b})"

def Desc.targetVar (d : Desc) : String :=
  match d with
  | Desc.at n _ _ => n
  | Desc.from n _ _ _ => n
  | Desc.between n _ _ => n

def Desc.containingVars (d : Desc) : Array String :=
  match d with
  | Desc.at n _ _ => #[n]
  | Desc.from n _ _ s => #[n, s]
  | Desc.between n a b => #[n, a, b]

/-- The input data. -/
abbrev Input := Array Desc

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parse_at : Parser Desc := do
  let n ← alphabets <* pstring " is at "
  let i ← number <* pstring ","
  let j ← number
  return Desc.at n i j

def parse_from : Parser Desc := do
  let n ← alphabets <* pstring " is "
  let i ← number_signed <* pstring ","
  let j ← number_signed <* pstring " from "
  let a ← alphabets
  return Desc.from n i j a

def parse_between : Parser Desc := do
  let n ← alphabets <* pstring " is between "
  let a ← alphabets <* pstring " and "
  let b ← alphabets
  return Desc.between n a b

def parse : String → Option Input := AoCParser.parse (separated parser eol)
where
  parser : Parser Desc := (attempt parse_at) <|> (attempt parse_from) <|> parse_between

end parser

namespace Part1

def solve (descriptions : Input) : Nat := Id.run do
  let vars : HashMap String Nat :=
    descriptions.foldl
        (fun acc d ↦ d.containingVars.foldl (·.insert ·) acc)
        (HashSet.emptyWithCapacity 100)
      |>.toArray
      |>.zipIdx
      |>.foldl (fun acc (n, i) ↦ acc.insert n i) (HashMap.emptyWithCapacity 100)
  let numVars : Nat := dbg s!"{vars.toList}" vars.size
  let mut assignsᵢ : Array (Nat × Nat × Int) := #[]
  let mut assignsⱼ : Array (Nat × Nat × Int) := #[]
  let mut rowCostraintsᵢ : Array (Nat × (Option Int × Option Int)) := #[]
  let mut rowCostraintsⱼ : Array (Nat × (Option Int × Option Int)) := #[]
  for (desc, row) in descriptions.zipIdx do
    match desc with
    | Desc.at target i j =>
      assignsᵢ := assignsᵢ.push (row, vars[target]!, 1)
      rowCostraintsᵢ := rowCostraintsᵢ.push (row, (some i, some i))
      assignsⱼ := assignsⱼ.push (row, vars[target]!, 1)
      rowCostraintsⱼ := rowCostraintsⱼ.push (row, (some j, some j))
    | Desc.from target i j source =>
      assignsᵢ := assignsᵢ.push (row, vars[target]!, 1)
      assignsᵢ := assignsᵢ.push (row, vars[source]!, -1)
      rowCostraintsᵢ := rowCostraintsᵢ.push (row, (some i, some i))
      assignsⱼ := assignsⱼ.push (row, vars[target]!, 1)
      assignsⱼ := assignsⱼ.push (row, vars[target]!, -1)
      rowCostraintsⱼ := rowCostraintsⱼ.push (row, (some j, some j))
    | Desc.between target a b =>
      assignsᵢ := assignsᵢ.push (row, vars[target]!, 2)
      assignsᵢ := assignsᵢ.push (row, vars[a]!, -1)
      assignsᵢ := assignsᵢ.push (row, vars[b]!, -1)
      rowCostraintsᵢ := rowCostraintsᵢ.push (row, (some 0, some 0))
      assignsⱼ := assignsⱼ.push (row, vars[target]!, 2)
      assignsⱼ := assignsⱼ.push (row, vars[a]!, -1)
      assignsⱼ := assignsⱼ.push (row, vars[b]!, -1)
      rowCostraintsⱼ := rowCostraintsⱼ.push (row, (some 0, some 0))
  -- let problem : Problem (2 * desriptions.size) (2 * descriptions.size) :=
  dbg s!"{assignsᵢ}" numVars

end Part1

namespace Part2

def solve (_ : Input) : Nat := Id.run do 0

end Part2

public def solve :=
  AocProblem.config 2026 07
    ((CiCL.T dbg (fun data ↦ s!"parsed as {data.getD #[] |>.toList}")) ∘ parser.parse) Part1.solve
    Part2.solve

end Y2026.Day07
