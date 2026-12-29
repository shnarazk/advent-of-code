module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
public import «AoC».Vec

namespace Y2026.Day10

open Std
open Dim2

inductive Region where
  | path
  | crystal
  | robot
  | shelter
deriving BEq

instance : Inhabited Region where
  default := Region.crystal

instance : Coe Region Char where
  coe r :=
    match r with
    | .path => '.'
    | .crystal => '#'
    | .robot => '@'
    | .shelter => 'S'

instance : Repr Region where
  reprPrec r _ := Format.text s!"{(↑r : Char)}"

instance : ToString Region where
  toString r := s!"{(↑r : Char)}"

-- #eval f!"{repr Region.path}"

abbrev Grid := Rect Region

/-- The input data. -/
abbrev Input := Array Grid

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parseRegion : Parser Region := do
  mnemonic .path <|> mnemonic .crystal <|> mnemonic .robot <|> mnemonic .shelter

#guard AoCParser.parse parseRegion "." == some Region.path

def parseLine : Parser (Array Region) := repeated parseRegion

def parseGrid : Parser Grid := Rect.of2DMatrix <$> separated parseLine eol

def parse : String → Option (Array Grid) := AoCParser.parse (separated parseGrid (eol *> eol))

end parser

namespace Part1

def distanceToShelter (mapping : Rect Region) (s : Vec₂) : Nat := Id.run do
  let unreachableNum := 100000000
  if mapping[s]! == Region.crystal then
    return unreachableNum
  let mut grid : Rect (Option Nat) := mapping.map (fun _ ↦ none) |>.set s (some 0)
  while true do
    for pos in mapping.range.iter do
      if mapping[pos]! != Region.crystal && grid[pos]!.isNone then
        let tmp : Option Nat :=
          Dir.fourNeighbors.iter
            |>.map (· + (↑pos : Vec₂))
            |>.filter grid.validIndex?
            |>.filterMap (grid[·]!)
            |>.toArray
            |> (fun l ↦ if l.isEmpty then none else some (1 + l.foldl min unreachableNum))
        grid := grid.set pos tmp
      if mapping[pos]! == Region.shelter then
        if let some d := grid[pos]! then
          return d
  unreachableNum

def solve (input : Input) : Nat :=
  input.iter.map (fun grid ↦
      let rs : Array Vec₂ := grid.enum.iter.filter (·.snd == Region.robot) |>.map (·.fst) |>.toArray
      rs.iter.map (distanceToShelter grid ·) |>.sum)
    |>.product

end Part1

namespace Part2

open Batteries

/-- instantiate like `State Vec₂` or  `State (Array Vec₂)` -/
structure State (α : Type) where
  distance : Nat
  data : α
deriving Repr

instance {α : Type} : Ord (State α) where
  compare a b := compare b.distance a.distance

def distanceTable (mapping : Rect Region) (shelters : Array Vec₂) : Rect (Option Nat) := Id.run do
  let infinity : Nat := 100000000
  let mut grid : Rect (Option Nat) := mapping.map (fun _ ↦ none)
  let mut toVisit : BinaryHeap (State Vec₂) := shelters.map (State.mk 0 ·) |>.toBinaryHeap
  while let some state := toVisit.max do
    toVisit := toVisit.popMax
    if state.distance < grid[state.data]!.getD infinity then
      grid := grid.set state.data state.distance
      for next in Dir.fourNeighbors.iter.map (· + state.data) |>.filter grid.validIndex? do
        if mapping[next]! != .crystal then
          toVisit := toVisit.insert (State.mk (state.distance + 1) next)
  grid

def estimatedCost (table : Rect (Option Nat)) (positions : Array Vec₂) : Option Nat :=
  let ds := positions.map (table[·]!)
  ds.iter.all (·.isSome) |>.then (fun _ ↦ ds.iter.filterMap (·) |>.fold max 0 |> (some ·))

abbrev S := State (Nat × Array Vec₂)

def newPositions (mapping : Rect Region) (positions : Array Vec₂) (dir : Vec₂) : Array Vec₂ :=
  positions.map (fun pos ↦
    let p := pos + dir
    if mapping[p]! == .crystal then pos else p)

def minSteps (grid : Rect Region) : Nat := Id.run do
  let robots := grid.enum.iter.filter (·.snd == Region.robot) |>.map (·.fst) |>.toArray
  let shelters := grid.enum.iter.filter (·.snd == Region.shelter) |>.map (·.fst) |>.toArray
  let mut visited : HashMap (Array Vec₂) Nat := HashMap.emptyWithCapacity 100
  let dists : Rect (Option Nat) := distanceTable grid shelters
  let init : S := State.mk (estimatedCost dists robots).get! (0, robots)
  let mut to_visit : BinaryHeap S := BinaryHeap.empty |>.insert init
  to_visit := to_visit.insert (State.mk (estimatedCost dists robots).get! (0, robots))
  while let some state := to_visit.max do
    to_visit := to_visit.popMax
    let d := state.distance - state.data.fst
    if let some d' := visited[state.data.snd]? then
      if d ≥ d' then continue
    if d == 0 then return state.data.fst
    visited := visited.insert state.data.snd state.data.fst
    for next in Dir.fourNeighbors.iter.map (newPositions grid state.data.snd ·) do
      if let some d := estimatedCost dists next then
        to_visit := to_visit.insert (State.mk (d + state.data.fst + 1) (state.data.fst + 1, next))
  dbg s!"{dists}" 0

def solve (input : Input) : Nat :=
  input.iter.map (minSteps ·) |>.map (fun x ↦ dbg s!"{x}" x) |>.product

end Part2

public def solve := AocProblem.config 2026 10 parser.parse Part1.solve Part2.solve

end Y2026.Day10
