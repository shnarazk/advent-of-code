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

open Std Dim2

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

namespace Part1

def solve (grid : Grid) : Nat := Id.run do
  let mut mapping := grid
  let mut updated : Bool := true
  while updated do
    updated := false
    for (pos, t) in mapping.enum do
      if let some c := t.change mapping pos then
        updated := true
        mapping := mapping.set pos c
  return evaluate mapping

end Part1

namespace Part2

def solve (_ : Grid) : Nat := Id.run do 0

end Part2

public def solve := AocProblem.config 2026 09 parser.parse Part1.solve Part2.solve

end Y2026.Day09
