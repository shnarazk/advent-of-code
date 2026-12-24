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
open Std.Internal.Parsec.String

def parse_line : Parser (Array Nat) := do separated number (pchar '-' <|> pchar ',')

#guard (AoCParser.parse parse_line "1-2,3") == some #[1, 2, 3]

def parse : String → Option Input := AoCParser.parse (separated parse_line eol)

#guard parse "1-2,3\
    \n6-9,8"
  == some #[#[1, 2, 3], #[6, 9, 8]]

end parser

namespace Part1

abbrev Adjacents := HashMap Nat (HashSet Nat)

def makeAdjacents (input : Input) : Adjacents := Id.run do
  let adjacents : Adjacents :=
    input.iter.fold
      (fun acc v ↦ Id.run do
        if h : v.size ≥ 2 then
          let mut hashmap := acc
          let b := v[0]'(by grind)
          for e in v.drop 1 do
            let mut bag1 := hashmap.getD b (HashSet.emptyWithCapacity 100)
            hashmap := hashmap.insert b (bag1.insert e)
            let mut bag2 := hashmap.getD e (HashSet.emptyWithCapacity 100)
            hashmap := hashmap.insert e (bag2.insert b)
          return hashmap
        else
          return acc)
      (HashMap.emptyWithCapacity 100)
  dbg s!"{adjacents.toList.map (fun a ↦ (a.fst, a.snd.toList))}" adjacents

def solve (input : Input) : Nat := Id.run do
  let adjacents : Adjacents := makeAdjacents input
  adjacents.size

end Part1

namespace Part2

def solve (_ : Input) : Nat := Id.run do 0

end Part2

public def solve := AocProblem.config 2026 06 parser.parse Part1.solve Part2.solve

end Y2026.Day06
