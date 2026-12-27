module

public import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import LPCore
public import LPBackendPure

abbrev Vec := Array Int

-- for debug
instance : Std.ToFormat Ordering where
  format o :=
    match o with
    | .lt => "lt"
    | .eq => "eq"
    | .gt => "gt"

namespace Y2025.Day10

abbrev Config := Array Bool × Array (Array Nat) × Array Nat

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parse_indicators := do
  let v ← pchar '[' *> repeated (pchar '.' <|> pchar '#') <* pchar ']'
  v.iter.map (· == '#') |>.toArray |> pure

#guard parse parse_indicators "[..#.]" == some #[false, false, true, false]

def parse_nums := separated number (pchar ',')

#guard parse parse_nums "42,31,8" == some #[42, 31, 8]

def parse_buttons := separated (pchar '(' *> parse_nums <* pchar ')') (pchar ' ')

#guard parse parse_buttons "(42,31) (4,31)" == some #[#[42, 31], #[4, 31]]

def parse_requirement := pchar '{' *> parse_nums <* pchar '}'

#guard parse parse_requirement "{42,31,4,31}" == some #[42, 31, 4, 31]

def parse_line := do
  let i ← parse_indicators <* pchar ' '
  let b ← parse_buttons <* pchar ' '
  let r ← parse_requirement
  return (i, b, r)

def parse : String → Option (Array Config) := AoCParser.parse parser
where
  parser : Parser (Array Config) := separated parse_line eol

#guard parse "[.#] (1,0) (2,4) {4,3}" == some (#[(#[false, true], #[#[1, 0], #[2, 4]], #[4, 3])])

end parser

namespace Part1

open Std

/-- return the status of lightscorresponding to the button `state` -/
def toIndicatorStatus (buttons : Array (Array Nat)) (state : Array Bool) (len : Nat) : Array Bool :=
  state.iter.enumerate.fold
    (fun acc (n, b) ↦ if b then buttons[n]!.iter.fold (fun acc i ↦ acc.modify i (!·)) acc else acc)
    (Array.replicate len false)

#guard toIndicatorStatus #[#[1], #[0, 2]] #[false, true] 3 == #[true, false, true]
#guard toIndicatorStatus #[#[1], #[1, 2]] #[true, true] 3 == #[false, false, true]

def solve' (setting : Config) : Nat := Id.run do
  let (indicator, buttons, _) := setting
  let len := indicator.size
  let mut toVisit : Array (Array Bool) := #[Array.replicate buttons.size false]
  while !toVisit.isEmpty do
    let mut next : HashSet (Array Bool) := HashSet.emptyWithCapacity 1
    for state in toVisit.iter do
      if toIndicatorStatus buttons state len == indicator then
        return (state.iter.filter (·) |>.length)
      for (i, b) in state.iter.enumerate do
        if b then continue
        let s := state.set! i true
        next := next.insert s
    toVisit := next.toArray
  10000

def solve (input : Array Config) : Nat := input.iter |>.map solve' |>.sum

end Part1

namespace Part2

open Std
open LP LP.Backend.Pure

/-
def runSolver (description : Config) (g : String) : Int := Id.run do
  let vars : HashMap String Nat :=
    descriptions.foldl
        (fun acc d ↦ d.containingVars.foldl (·.insert ·) acc)
        (HashSet.emptyWithCapacity 100)
      |>.toArray
      |>.zipIdx
      |>.foldl (fun acc (n, i) ↦ acc.insert n i) (HashMap.emptyWithCapacity 100)
  let numVars : Nat := vars.size
  let mut assigns /- : Array (Nat × Nat × Int) -/ := #[]
  let mut rowCostraints : Vector (Option Rat × Option Rat) descriptions.size :=
    Vector.replicate descriptions.size (none, none)
  let mut colCostraints : Vector (Option Rat × Option Rat) numVars :=
    Vector.replicate numVars (none, none)
  if h1 : descriptions.size = 0 ∨ numVars = 0 then
    return 0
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
        assigns := assigns.push (r, vi target, 1)
        rowCostraints := rowCostraints.set! row (some i, some i)
      | Desc.from target i j source =>
        assignsᵢ := assignsᵢ.push (r, vi target, 1)
        assignsᵢ := assignsᵢ.push (r, vi source, -1)
        rowCostraintsᵢ := rowCostraintsᵢ.set! row (some i, some i)
      | Desc.between target a b =>
        assigns := assigns.push (r, vi target, 2)
        assigns := assigns.push (r, vi a, -1)
        assigns := assigns.push (r, vi b, -1)
        rowCostraints := rowCostraints.set! r (some 0, some 0)
    let goal := Vector.replicate numVars 0 |>.set! vars[g]! 1
    let problem : Problem descriptions.size numVars := {
      c := goal
      a := assigns
      rowBounds := rowCostraints
      colBounds := colCostraints
    }
    let shovel : Rat :=
      match Backend.Pure.Simplex.solve {} problemᵢ with
      | .error e => dbg s!"solve failed: {repr e}" 0
      | .ok r =>
        match r.status with
        | .optimal => r.objective.getD 0
        | _ => dbg s!"could not solve" 0
    shovelᵢ.toFloat.toInt64
-/

def solve (input : Array Config) : Nat := input.iter |>.map (fun (_, _, _) ↦ 0) |>.sum

end Part2

public def solve := AocProblem.config 2025 10 parser.parse Part1.solve Part2.solve

end Y2025.Day10
