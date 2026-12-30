module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
public import «AoC».Vec

namespace Y2026.Day09

open Std Dim2 Dir

inductive Tile where
  | obs
  | dmg
  | ver
  | hor
  | cbr
  | cbl
  | car
  | cal
deriving BEq, Hashable, Repr

instance : Inhabited Tile where
  default := .obs

instance : Coe Tile Char where
  coe t :=
    match t with
    | .obs => '#'
    | .dmg => '.'
    | .ver => '|'
    | .hor => '-'
    | .cbr => 'F'
    | .cbl => '7'
    | .car => 'L'
    | .cal => 'J'

#guard (↑Tile.obs : Char) == '#'

instance : ToString Tile where
  toString s := s!"{(↑s : Char)}"

instance : Coe Tile Nat where
  coe t :=
    match t with
    | .obs => 0
    | .dmg => 0
    | .ver => 2
    | .hor => 3
    | .cbr => 5
    | .cbl => 7
    | .car => 11
    | .cal => 13

abbrev Grid := Rect Tile

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parseTile : Parser Tile := do
  mnemonic Tile.obs <|> mnemonic Tile.dmg <|> mnemonic Tile.ver <|> mnemonic Tile.hor
    <|> mnemonic Tile.cbr <|> mnemonic Tile.cbl <|> mnemonic Tile.car <|> mnemonic Tile.cal

def parseLine : Parser (Array Tile) := repeated parseTile
def parseGrid : Parser Grid := Rect.of2DMatrix <$> separated parseLine eol

def parse : String → Option Grid := AoCParser.parse parseGrid

end parser

def Tile.change (self : Tile) (grid : Grid) (pos : Vec₂) : Option Tile := Id.run do
  if self != .dmg then return none
  let mut neighbors : Array Int := #[0, 0, 0, 0]
  -- N
  match grid[pos + Dir.N]? with
  | none | some .obs | some .hor | some .car | some .cal => neighbors := neighbors.set! 0 (-1)
  | some .ver | some .cbr | some .cbl => neighbors := neighbors.set! 0 1
  | some .dmg => ()
  -- S
  match grid[pos + Dir.S]? with
  | none | some .obs | some .hor | some .cbr | some .cbl => neighbors := neighbors.set! 1 (-1)
  | some .ver | some .car | some .cal => neighbors := neighbors.set! 1 1
  | some .dmg => ()
  -- W
  match grid[pos + Dir.W]? with
  | none | some .obs | some .ver | some .cbl | some .cal => neighbors := neighbors.set! 2 (-1)
  | some .hor | some .cbr | some .car => neighbors := neighbors.set! 2 1
  | some .dmg => ()
  -- E
  match grid[pos + Dir.E]? with
  | none | some .obs | some .ver | some .cbr | some .car => neighbors := neighbors.set! 3 (-1)
  | some .hor | some .cbl | some .cal => neighbors := neighbors.set! 3 1
  | some .dmg => ()
  match neighbors with
  | #[-1, 0, -1, 0] | #[0, 1, 0, 1] | #[-1, 1, -1, 1] => some .cbr
  | #[0, -1, 0, -1] | #[1, 0, 1, 0] => some .cal
  | #[-1, 0, 0, -1] | #[0, 1, 1, 0] => some .cbl
  | #[0, -1, -1, 0] | #[1, 0, 0, 1] => some .car
  | #[1, 1, 0, 0]
  | #[0, 0, -1, -1]
  | #[1, 1, -1, 0]
  | #[0, 1, -1, -1]
  | #[1, 0, -1, -1]
  | #[1, 1, -1, -1]
  | #[1, 1, 0, -1] =>
    some .ver
  | #[0, 0, 1, 1] | #[-1, -1, 1, 0] | #[-1, -1, 0, 1] | #[-1, -1, 1, 1] | #[-1, -1, 0, 0] =>
    some .hor
  | #[0, -1, 1, -1] | #[1, -1, 0, -1] | #[1, -1, 1, 0] | #[1, 0, 1, -1] | #[1, -1, 1, -1] =>
    some .cal
  | #[-1, 0, 1, -1] | #[0, 1, 1, -1] | #[-1, 1, 1, 0] | #[-1, 1, 0, -1] =>
    some .cbl
  | #[0, -1, -1, 1] | #[1, -1, -1, 0] | #[1, -1, 0, 1] | #[1, 0, -1, 1] | #[1, -1, -1, 1] =>
    some .car
  | #[-1, 1, -1, 0] | #[-1, 0, -1, 1] | #[-1, 1, 0, 1] | #[0, 1, -1, 1] => some .cbr
  | #[0, -1, 1, 1] | #[-1, 0, 1, 1] => some .hor
  | #[-1, 1, 1, -1] => some .cbl
  | _ => none

def evaluate (g : Grid) : Nat :=
  g.enum.iter.fold (fun acc (p, t) => acc + (p.fst + p.snd * 1000 + 1) * ↑t) 0

def Tile.dirs : Tile → Array Dir
  | .ver => #[.N, .S]
  | .hor => #[.E, .W]
  | .cbr => #[.S, .E]
  | .cbl => #[.S, .W]
  | .car => #[.N, .E]
  | .cal => #[.N, .W]
  | .obs | .dmg => #[]

/-- The six shapes a damaged tile can take -/
def shapes : Array Tile := #[.ver, .hor, .cbr, .cbl, .car, .cal]

/-- Whether a tile links to its neighbor in directions `d`. -/
def Tile.connects (self : Tile) (d : Dir) : Bool := self.dirs.contains d

/-- Return the number of unconnected links at `pos` -/
def cellCost (grid : Rect Tile) (pos : Vec₂) : Nat :=
  if let some t := grid[pos]? then
    t.dirs.filter (fun (dir : Dir) ↦
        if let some t' := grid[pos + dir]? then ! t'.dirs.contains dir.opposite else true)
      |>.size
  else
    0

/-- Note: this function requires a valid `pos`. It's caller's obligation -/
def localCost (grid : Rect Tile) (pos : Vec₂) (tile : Tile := grid[pos]!) : Nat :=
  let grid' := grid.set pos tile
  (cellCost grid' pos) + (Dir.fourDirs.map (fun (d : Dir) ↦ cellCost grid' (pos + d)) |>.sum)

def bestTile (grid : Rect Tile) (pos : Vec₂) : Tile :=
  shapes
    |>.foldl
      (fun (best, tile) t ↦
        let c := localCost grid pos t
        if c < best then (c, t) else (best, tile))
      (localCost grid pos shapes[0]!, shapes[0]!)
    |>.snd

/-- Return the total number of unconnected links over the grid -/
def conflicts (grid : Rect Tile) : Nat := grid.enum.iter.map (fun (p, _) ↦ cellCost grid ↑p) |>.sum

def expand (grid : Grid) : Grid := Id.run do
  let mut mapping := grid
  let mut updated : Bool := true
  while updated do
    updated := false
    for (pos, t) in mapping.enum do
      if let some c := t.change mapping pos then
        updated := true
        mapping := mapping.set pos c
  return mapping

/-- Return the number of closed circuits. -/
def loopCount (grid : Rect Tile) : Nat := Id.run do
  let mut kind : Nat := 0
  let mut belongs : Rect (Option Nat) := grid.map (fun k ↦ if k == .obs then some kind else none)
  while let some (p, _) := belongs.enum.iter.find? (fun (p, k) ↦ k.isNone && grid[p]! != .dmg) do
    kind := kind + 1
    let mut toVisit := #[(↑p : Vec₂)]
    while !toVisit.isEmpty do
      let p := toVisit[toVisit.size - 1]!
      toVisit := toVisit.pop
      if belongs[p]!.isNone then
        belongs := belongs.set p (some kind)
        for q in grid[p]!.dirs.map (fun (d : Dir) ↦ p + d) |>.filter grid.validIndex? do
          toVisit := toVisit.push q
  kind

@[inline]
def solved (grid : Rect Tile) : Bool :=
  conflicts grid == 0 && ! grid.enum.any (·.snd == .dmg) && loopCount grid == 1

def minimizeConflicts (grid : Rect Tile) : Rect Tile := Id.run do
  let mut g := expand grid
  let mut gen := mkStdGen
  let targets : Array Vec₂ := grid.enum.filter (·.snd == Tile.dmg) |>.map (·.fst)
  for _ in 0...600 do
    if solved g then return (dbg s!"found" g)
    let cands := targets.filter (localCost g · > 0)
    let (idx, gen') := randNat gen 0 (cands.size - 1)
    gen := gen'
    let p := cands[idx]!
    g := g.set p (bestTile g p)
  g

namespace Part1

def solve (grid : Grid) : Nat := evaluate (expand grid)

end Part1

namespace Part2

def solve (grid : Grid) : Nat := Id.run do
  let solved := minimizeConflicts grid
  evaluate solved
-- dbg s!"{solved}" (evaluate solved)

end Part2

public def solve := AocProblem.config 2026 09 parser.parse Part1.solve Part2.solve

end Y2026.Day09
