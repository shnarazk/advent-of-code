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

def Tile.toCost (self : Tile) : Nat :=
  match self with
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

def shortestPath (_grid : Grid) (_be _en : Vec₂) : Nat := Id.run do 0

namespace Part1

def solve (grid : Grid) : Nat := Id.run do return dbg s!"{grid}" 1

end Part1

namespace Part2

def solve (_ : Grid) : Nat := Id.run do 0

end Part2

public def solve := AocProblem.config 2026 09 parser.parse Part1.solve Part2.solve

end Y2026.Day09
