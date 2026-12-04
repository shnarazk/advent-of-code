module

public import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator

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
deriving BEq, Hashable, Repr

instance : Inhabited Color where
  default := Color.X

def evaluate (v : Array Color) : Nat := Id.run do
  for size in 1...v.size do
    let mut shift : Bool := false
    let mut p : Array Color := Array.replicate size Color.X
    for (c, i) in v.zipIdx do
      if c == Color.X then
        continue
      if p[i % size]! == c then
        continue
      if p[i % size]! == Color.X then
        p := p.set! (i % size) c
        continue
      shift := true
      break
    if !shift then return size
  0

abbrev Input := Array (Array Color)

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String
open CiCL

def parse_color : Parser Color := do
  ((K Color.X) <$> pchar '?')
    <|> ((K Color.R) <$> pchar 'r')
    <|> ((K Color.O) <$> pchar 'o')
    <|> ((K Color.Y) <$> pchar 'y')
    <|> ((K Color.G) <$> pchar 'g')
    <|> ((K Color.B) <$> pchar 'b')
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
