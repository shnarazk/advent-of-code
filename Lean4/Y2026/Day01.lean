module

public import Itertools
public import WinnowParsers
public import «AoC».Basic

namespace Y2026.Day01

open Std

abbrev Input := Array Nat

def Input.new (v : Array Nat) : Input :=
  v.iter.fold
      (·.alter · (·.map (· + 1) <|> some 1))
      (HashMap.emptyWithCapacity 100)
    |>.toArray.qsort (·.snd < ·.snd)
    |>.map (·.fst)

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parse : String → Option Input := AoCParser.parse parser
  where
    parser : Parser Input := Input.new <$> separated number eol

end parser

namespace Part1

def solve (data : Input) : Nat := data.drop (data.size - 3) |>.iter |>.product

end Part1

namespace Part2

def solve (data : Input) : Nat := data.take 3 |>.iter |>.product

end Part2

public def solve := AocProblem.config 2026 01 parser.parse Part1.solve Part2.solve

end Y2026.Day01
