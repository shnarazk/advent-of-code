module

public import Itertools
public import WinnowParsers
public import «AoC».Basic

namespace Y2026.Day03

open Std

abbrev Input := HashSet (Int × Int)

def Input.new (a : Array (Array Bool)) : Input := Id.run do
  let mut hs : HashSet (Int × Int) := HashSet.emptyWithCapacity 100
  for (l, i) in a.zipIdx do
    for (b, j) in l.zipIdx do
      if b then hs := hs.insert (↑ i, ↑ j)
  hs

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parse_line : Parser (Array Bool) := do repeated ((· == '#') <$> (pchar '.' <|> pchar '#'))

def parse : String → Option Input := AoCParser.parse (Input.new <$> separated parse_line eol)

end parser

namespace Part1

def solve (table : Input) : Nat := Id.run do
  let mut count : Nat := 0
  for p0 in table do
    for p1 in table do
      if p0 == p1 then continue
      if !(p0.fst < p1.fst && p0.snd < p1.snd) then continue
      let v := (p1.fst - p0.fst, p1.snd - p0.snd)
      if v.fst != v.snd then continue
      let p2 := (p0.fst, p0.snd + v.fst)
      let p3 := (p1.fst, p1.snd - v.fst)
      if table.contains p2 && table.contains p3 then count := count + 1
  count

end Part1

namespace Part2

def solve (table : Input) : Nat := Id.run do
  let mut count : Nat := 0
  for p0 in table do
    for p1 in table do
      if p0 == p1 then continue
      let v : (Int × Int) := (p1.fst - p0.fst, p1.snd - p0.snd)
      if !(v.fst ≥ 0 && v.snd ≥ 0) || (v.fst == 0 && v.snd != 0) then continue
      let p2 := (p0.fst - v.snd, p0.snd + v.fst)
      let p3 := (p1.fst - v.snd, p1.snd + v.fst)
      if table.contains p2 && table.contains p3 then
        count := count + 1
  count

end Part2

public def solve := AocProblem.config 2026 03 parser.parse Part1.solve Part2.solve

end Y2026.Day03
