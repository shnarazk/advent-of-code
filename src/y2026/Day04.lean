module

public import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import AoCLib.Basic
public meta import AoCLib.Basic
public import AoCLib.Combinator

namespace Y2026.Day04

open Std

inductive Color where
  | X
  | R
  | O
  | Y
  | G
  | B
  | V
deriving BEq, Repr

instance : Inhabited Color where
  default := Color.X

/-- Whether `v` folds onto a string of length `size`, with `p` the partial result. -/
def fits (v : Array Color) (size : Nat) : Bool := go 0 (Array.replicate size Color.X)
where
  go (i : Nat) (p : Array Color) : Bool :=
    if h : i < v.size then
      let c := v[i]
      let j := i % size
      if c == Color.X || p[j]! == c then
        go (i + 1) p
      else if p[j]! == Color.X then
        go (i + 1) (p.set! j c)
      else
        false
    else
      true
  termination_by v.size - i

def evaluate (v : Array Color) : Nat := Id.run do
  for size in 1...=v.size do
    if fits v size then return size
  0

abbrev Input := Array (Array Color)

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String
open CiCL

def parse_color : Parser Color := do
  ((K Color.X) <$> pchar '?') <|> ((K Color.R) <$> pchar 'r') <|> ((K Color.O) <$> pchar 'o')
    <|> ((K Color.Y) <$> pchar 'y') <|> ((K Color.G) <$> pchar 'g') <|> ((K Color.B) <$> pchar 'b')
    <|> ((K Color.V) <$> pchar 'v')

def parse_line : Parser (Array Color) := repeated parse_color

def parse : String → Option Input := AoCParser.parse (separated parse_line eol)

end parser

namespace Part1

def solve (lines : Input) : Nat := lines.iter |>.map evaluate |>.sum

end Part1

namespace Part2

def solve (lines : Input) : Nat := evaluate lines.flatten

end Part2

public def solve := AocProblem.config 2026 04 parser.parse Part1.solve Part2.solve

end Y2026.Day04
