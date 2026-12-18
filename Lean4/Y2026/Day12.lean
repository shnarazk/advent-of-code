module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
-- public import «AoC».Vec

namespace Y2026.Day12

open Std

/-- The input data. -/
structure Input where
  room_id : Char
  recursive_map : Array (Array Char)
  mundane_map : Array (Array Bool)
deriving BEq, Hashable, Repr

instance : ToString Input where
  toString s := s!"«{s.room_id}: {s.recursive_map.size}-{s.mundane_map.size}»"

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def room_id : Parser Char := asciiLetter <|> digit

def parse_room_id : Parser Char := pstring "Room \"" *> room_id <* pstring "\":"

#guard AoCParser.parse parse_room_id "Room \"1\":" == some '1'

def parse_recursive_map : Parser (Array (Array Char)) := do separated (repeated room_id) eol

-- #guard AoCParser.parse parse_recursive_map "12\nA3" == some #[#['1', '2'], #['A', '3']]

def parse_mundane_map : Parser (Array (Array Bool)) := do
  separated (repeated ((· = '#') <$> (pchar '.' <|> pchar '#'))) eol

def parse_maze : Parser Input := do
  Input.mk <$> (parse_room_id <* eol <* eol) <*> (parse_recursive_map <* eol <* eol)
    <*> parse_mundane_map

def parse : String → Option (Array Input) := AoCParser.parse (separated parser (eol <* eol <* eol))
where
  parser : Parser Input := parse_maze

#guard AoCParser.parse number "123" == some 123

end parser

namespace Part1

def solve (_ : Array Input) : Nat := Id.run do 0

end Part1

namespace Part2

def solve (_ : Array Input) : String := "\"Completed 2026!\""

end Part2

public def solve :=
  AocProblem.config 2026 12 ((CiCL.T dbg (fun data ↦ s!"parsed as {data}")) ∘ parser.parse)
    Part1.solve Part2.solve

end Y2026.Day12
