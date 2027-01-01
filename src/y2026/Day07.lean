module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import AoCLib.Basic
public meta import AoCLib.Basic
public import AoCLib.Combinator
public import LPCore
public import LPBackendPure

namespace Y2026.Day07

open Std
open LP LP.Backend.Pure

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

def runSolver (descriptions : Input) (g : String) : String := Id.run do
  let vars : HashMap String Nat :=
    descriptions.foldl
        (fun acc d ↦ d.containingVars.foldl (·.insert ·) acc)
        (HashSet.emptyWithCapacity 100)
      |>.toArray
      |>.zipIdx
      |>.foldl (fun acc (n, i) ↦ acc.insert n i) (HashMap.emptyWithCapacity 100)
  let numVars : Nat := vars.size
  let mut assignsᵢ /- : Array (Nat × Nat × Int) -/ := #[]
  let mut assignsⱼ /- : Array (Nat × Nat × Int) -/ := #[]
  let mut rowCostraintsᵢ : Vector (Option Rat × Option Rat) descriptions.size :=
    Vector.replicate descriptions.size (none, none)
  let mut rowCostraintsⱼ : Vector (Option Rat × Option Rat) descriptions.size :=
    Vector.replicate descriptions.size (none, none)
  let mut colCostraintsᵢ : Vector (Option Rat × Option Rat) numVars :=
    Vector.replicate numVars (none, none)
  let mut colCostraintsⱼ : Vector (Option Rat × Option Rat) numVars :=
    Vector.replicate numVars (none, none)
  if h1 : descriptions.size = 0 ∨ numVars = 0 then
    return "0"
  else
    have hd : descriptions.size ≠ 0 := by grind
    have hv : numVars ≠ 0 := by grind
    have : NeZero descriptions.size := by exact { out := hd }
    have : NeZero numVars := by exact { out := hv }
    let vi : String → Fin numVars := (fun s ↦ Fin.ofNat numVars vars[s]!)
    for (desc, row) in descriptions.zipIdx do
      let r : Fin descriptions.size := Fin.ofNat descriptions.size row
      match desc with
      | Desc.at target i j =>
        assignsᵢ := assignsᵢ.push (r, vi target, 1)
        rowCostraintsᵢ := rowCostraintsᵢ.set! row (some i, some i)
        assignsⱼ := assignsⱼ.push (r, vi target, (1 : Rat))
        rowCostraintsⱼ := rowCostraintsⱼ.set! row (some j, some j)
      | Desc.from target i j source =>
        assignsᵢ := assignsᵢ.push (r, vi target, 1)
        assignsᵢ := assignsᵢ.push (r, vi source, -1)
        rowCostraintsᵢ := rowCostraintsᵢ.set! row (some i, some i)
        assignsⱼ := assignsⱼ.push (r, vi target, 1)
        assignsⱼ := assignsⱼ.push (r, vi source, -1)
        rowCostraintsⱼ := rowCostraintsⱼ.set! row (some j, some j)
      | Desc.between target a b =>
        assignsᵢ := assignsᵢ.push (r, vi target, 2)
        assignsᵢ := assignsᵢ.push (r, vi a, -1)
        assignsᵢ := assignsᵢ.push (r, vi b, -1)
        rowCostraintsᵢ := rowCostraintsᵢ.set! r (some 0, some 0)
        assignsⱼ := assignsⱼ.push (r, vi target, 2)
        assignsⱼ := assignsⱼ.push (r, vi a, -1)
        assignsⱼ := assignsⱼ.push (r, vi b, -1)
        rowCostraintsⱼ := rowCostraintsⱼ.set! r (some 0, some 0)
    let goal := Vector.replicate numVars 0 |>.set! vars[g]! 1
    let problemᵢ : Problem descriptions.size numVars := {
      c := goal
      a := assignsᵢ
      rowBounds := rowCostraintsᵢ
      colBounds := colCostraintsᵢ
    }
    let shovelᵢ : Rat :=
      match Backend.Pure.Simplex.solve {} problemᵢ with
      | .error e => dbg s!"solve failed: {repr e}" 0
      | .ok r =>
        match r.status with
        | .optimal => r.objective.getD 0
        | .infeasible => dbg "infeasible (with Lean proof)" 0
        | .unbounded => dbg "unbounded (with Lean proof)" 0
        | _ => dbg s!"unchecked" 0
    let problemⱼ : Problem descriptions.size numVars := {
      c := goal
      a := assignsⱼ
      rowBounds := rowCostraintsⱼ
      colBounds := colCostraintsⱼ
    }
    let shovelⱼ : Rat :=
      match Backend.Pure.Simplex.solve {} problemⱼ with
      | .error e => dbg s!"solve failed: {repr e}" 0
      | .ok r =>
        match r.status with
        | .optimal => r.objective.getD 0
        | .infeasible => dbg "infeasible (with Lean proof)" 0
        | .unbounded => dbg "unbounded (with Lean proof)" 0
        | _ => dbg s!"unchecked" 0
    s!"\"{shovelᵢ.toFloat.toInt64.toNatClampNeg},{shovelⱼ.toFloat.toInt64.toNatClampNeg}\""

namespace Part1

def solve (descriptions : Input) : String := runSolver descriptions "SHOVEL"

end Part1

namespace Part2

def solve (descriptions : Input) : String := runSolver descriptions "X"

end Part2

public def solve := AocProblem.config 2026 07 parser.parse Part1.solve Part2.solve

end Y2026.Day07
