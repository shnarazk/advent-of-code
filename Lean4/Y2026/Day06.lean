module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator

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

/-- node_id → { node_id } : `HashMap Nat (HashSet Nat)` -/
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
  adjacents

def buildLayers (input : Input) : Array (Array Nat × Array Nat) := Id.run do
  let mut layers : Array (Array Nat × Array Nat) := #[]
  let mut adjacents : Adjacents := makeAdjacents input
  while adjacents.size > 1 do
    let inner : Nat := adjacents.values.map (·.size) |>.max!
    let mut corners : Array Nat := #[]
    let mut edges : Array Nat := #[]
    let mut outers : HashSet Nat := HashSet.emptyWithCapacity 100
    for (node, bag) in adjacents do
      if bag.size < inner then
        outers := outers.insert node
        if bag.size == 2 then
          corners := corners.push node
        else if bag.size == 3 then
          edges := edges.push node
    let mut tmp : Adjacents := HashMap.emptyWithCapacity 100
    for (n, bag) in adjacents do
      if bag.size == inner then
        tmp := tmp.insert n (bag.filter (fun o ↦ ! outers.contains o))
    layers := layers.push (corners, edges)
    adjacents := tmp
  layers.push (#[adjacents.keys[0]!], #[])

namespace Part1

def solve (input : Input) : Nat := Id.run do (buildLayers input).toList.getLast!.fst[0]!

end Part1

namespace Part2

def solve (input : Input) : Nat := Id.run do
  let rules :=
    if input.size == 7 then
      #[(11, 20), (10, 22), (12, 20)]
    else
      #[]
  let target :=
    if input.size == 7 then
      7
    else
      2026
  let layers := buildLayers input
  dbg s!"{target}:{rules} :: {layers[layers.size - 1]!.fst[0]!}" 0

end Part2

public def solve := AocProblem.config 2026 06 parser.parse Part1.solve Part2.solve

end Y2026.Day06
