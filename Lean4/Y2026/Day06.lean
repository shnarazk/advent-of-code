module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
-- public import «AoC».Vec

namespace Y2026.Day06

open Std

abbrev Input := Array (Array Nat)

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parse_line : Parser (Array Nat) := do separated number (pchar '-' <|> pchar ',')

#guard (AoCParser.parse parse_line "1-2,3") == some #[1, 2, 3]

def parse : String → Option Input := AoCParser.parse (separated parse_line eol)

#guard parse "1-2,3\
    \n6-9,8"
  == some #[#[1, 2, 3], #[6, 9, 8]]

end parser

namespace Part1

def solve (_ : Input) : Nat := Id.run do 0

end Part1

namespace Part2

def solve (_ : Input) : Nat := Id.run do 0

end Part2

public def solve := AocProblem.config 2026 06 parser.parse Part1.solve Part2.solve

end Y2026.Day06


