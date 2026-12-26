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

instance : Repr Region where
  reprPrec r _ :=
    Format.text (match r with
      | .path => "."
      | .crystal => "#"
      | .robot => "@"
      | .shelter => "S")

instance : ToString Region where
  toString r :=
    match r with
    | .path => "."
    | .crystal => "#"
    | .robot => "@"
    | .shelter => "S"

-- #eval f!"{repr Region.path}"

abbrev Grid := Rect Region

/-- The input data. -/
abbrev Input := Array Grid

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parseRegion : Parser Region := do
  mnemonic '.' .path <|> mnemonic '#' .crystal <|> mnemonic '@' .robot <|> mnemonic 'S' .shelter

#guard AoCParser.parse parseRegion "." == some Region.path

def parseLine : Parser (Array Region) := repeated parseRegion

def parseGrid : Parser Grid := Rect.of2DMatrix <$> separated parseLine eol

def parse : String → Option (Array Grid) := AoCParser.parse (separated parseGrid (eol *> eol))

end parser

namespace Part1

def solve (input : Input) : Nat := Id.run do (dbg s!"{input}" 0)

end Part1

namespace Part2

def solve (_ : Input) : Nat := Id.run do 0

end Part2

public def solve := AocProblem.config 2026 10 parser.parse Part1.solve Part2.solve

end Y2026.Day10
