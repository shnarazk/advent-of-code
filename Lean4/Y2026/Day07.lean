module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
-- public import «AoC».Vec

namespace Y2026.Day07

open Std

inductive Desc where
  | at (n : String) (i j : Int)
  | from (n : String) (i j : Int) (a : String)
  | between (n a b : String)

/-- The input data. -/
abbrev Input := Array Desc

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parse_at : Parser Desc := do
  let n ← alphabets <* pstring " is at "
  let i ← number <* pstring ","
  let j ← number
  return Desc.at n i j

def parse_from : Parser Desc := do
  let n ← alphabets <* pstring " is "
  let i ← number_signed <* pstring ","
  let j ← number_signed <* pstring " from "
  let a ← alphabets
  return Desc.from n i j a

def parse_between : Parser Desc := do
  let n ← alphabets <* pstring " is between "
  let a ← alphabets <* pstring " and "
  let b ← alphabets
  return Desc.between n a b

def parse : String → Option Input := AoCParser.parse (separated parser eol)
where
  parser : Parser Desc := (attempt parse_at) <|> (attempt parse_from) <|> parse_between

#guard AoCParser.parse number "123" == some 123

end parser

namespace Part1

def solve (_ : Input) : Nat := Id.run do 0

end Part1

namespace Part2

def solve (_ : Input) : Nat := Id.run do 0

end Part2

public def solve :=
  AocProblem.config 2026 07
    ((CiCL.T dbg (fun data ↦ s!"parsed as {data.getD #[] |>.size}")) ∘ parser.parse) Part1.solve
    Part2.solve

end Y2026.Day07
