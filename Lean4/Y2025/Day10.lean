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

/-- buttons, buttonEffects, goalState -/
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

partial def runSolver (buttons : Array (Array Nat)) (lights' : Array Nat) (lowerLimit : Rat := 0)
    : Nat := Id.run do
  let lights :=
    if lowerLimit = 0 then
      lights'
    else
      lights'.push 1
  let mut assigns /- : Array (Nat × Nat × Int) -/ := #[]
  let mut rowCostraints : Vector (Option Rat × Option Rat) lights.size :=
    Vector.replicate lights.size (none, none)
  let colCostraints : Vector (Option Rat × Option Rat) buttons.size :=
    Vector.replicate buttons.size (some 0, none)
  if h1 : lights.size = 0 ∨ buttons.size = 0 then
    return 0
  else
    have hd : lights.size ≠ 0 := by grind
    have hv : buttons.size ≠ 0 := by grind
    have : NeZero lights.size := by exact { out := hd }
    have : NeZero buttons.size := by exact { out := hv }
    for (target, row) in lights.zipIdx do
      for (button, col) in buttons.zipIdx do
        for effect in button do
          if effect == row then
            let c : Fin buttons.size := Fin.ofNat buttons.size col
            let r : Fin lights.size := Fin.ofNat lights.size row
            assigns := assigns.push (r, c, (1 : Rat))
      rowCostraints := rowCostraints.set! row (some target, some target)
    if lowerLimit > 0 then
      for i in 0...buttons.size do
        let c : Fin buttons.size := Fin.ofNat buttons.size i
        let r : Fin lights.size := Fin.ofNat lights.size (lights.size - 1)
        assigns := assigns.push (r, c, 1)
      rowCostraints := rowCostraints.set! (lights.size - 1) (some lowerLimit, none)
    let goal := Vector.replicate buttons.size 1
    let problem : Problem lights.size buttons.size := {
      c := goal
      a := assigns
      rowBounds := rowCostraints
      colBounds := colCostraints
    }
    match Backend.Pure.Simplex.solve { sense := .minimize } problem with
    | .error e => return dbg s!"solve failed: {repr e}" 0
    | .ok r =>
      match r.status with
      | .optimal =>
        let ans := r.objective.getD 0
        if let some v := r.certificate.primal then
          if ans.den > 1 then
            return runSolver buttons lights' (dbg s!"restartA({ans})" (ans.floor + 1))
          if ! v.all (fun r ↦ r.den == 1) then
            return runSolver buttons lights' (dbg s!"restartB({repr r})" (ans.ceil + 1))
          return dbg s!"r: {repr r}" ans.floor.toNat
        runSolver buttons lights' (dbg s!"restart({ans})" (ans.floor + 0))
      | _ => dbg s!"could not solve:{repr r.status}" 0

def solve (input : Array Config) : Nat := input.iter |>.map (fun (_, b, l) ↦ runSolver b l) |>.sum

end Part2

public def solve := AocProblem.config 2025 10 parser.parse Part1.solve Part2.solve

end Y2025.Day10
