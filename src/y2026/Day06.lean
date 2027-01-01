module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import AoCLib.Basic
public meta import AoCLib.Basic
public import AoCLib.Combinator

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

/-- return `Array (corners × edges)` from outermost to the center -/
def buildLayers (adjacents' : Adjacents) : Array (Array Nat × Array Nat) := Id.run do
  let mut layers : Array (Array Nat × Array Nat) := #[]
  let mut adjacents : Adjacents := adjacents'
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
        tmp := tmp.insert n (bag.filter (! outers.contains ·))
    layers := layers.push (corners, edges)
    adjacents := tmp
  layers.push (#[adjacents.keys[0]!], #[])

namespace Part1

def solve (input : Input) : Nat := Id.run do
  let adjacents : Adjacents := makeAdjacents input
  (buildLayers adjacents).toList.getLast!.fst[0]!

end Part1

namespace Part2

abbrev Path := Array Nat

def nodesOnPath (adjacents : Adjacents) (edges : Array Nat) (s : Nat) (e : Nat)
    : Array Nat := Id.run do
  let mut toVisit : Array Path := #[#[s]]
  while !toVisit.isEmpty do
    let path := toVisit[toVisit.size - 1]!
    toVisit := toVisit.pop
    let p := path[path.size - 1]!
    for next in adjacents[p]! do
      if path.contains next then continue
      if next == e then
        return path.drop 1
      if edges.all (· != next) then continue
      toVisit := toVisit.push (path.push next)
  #[]

def topologicalMapping
    (adjacents : Adjacents) (center offset : Nat) (mapping : HashMap (Nat × Nat) Nat)
    (cands : Array Nat)
    : Array Nat :=
  #[
    (center - offset, center - offset),
    (center - offset, center + offset),
    (center + offset, center - offset),
    (center + offset, center + offset)
  ]
    |>.map (fun pos ↦ Id.run do
      let mut basin : HashSet Nat := HashSet.emptyWithCapacity 4
      for n1 in adjacents[mapping[pos]!]! do
        for n2 in adjacents[n1]! do
          basin := basin.insert n2
      cands.find? (basin.contains ·) |>.getD 111222000)

def solve (input : Input) : String := Id.run do
  let rules :=
    if input.size == 7 then
      #[(11, 20), (10, 22), (12, 20)]
    else
      #[(47, 30), (29, 59), (56, 35)]
  let targetId :=
    if input.size == 7 then
      7
    else
      2026
  let adjacents : Adjacents := makeAdjacents input
  let grid_length := adjacents.size.sqrt
  let layers := buildLayers adjacents
  assert! layers.any (fun (cs, es) ↦ cs.contains 1 || es.contains 1)
  assert! layers.any (fun (cs, es) ↦ cs.contains 2 || es.contains 2)
  assert! layers.any (fun (cs, es) ↦ cs.contains 3 || es.contains 3)
  let centerId := layers.toList.getLast!.fst[0]!
  let center := (grid_length - 1) / 2
  let mut mapping : HashMap (Nat × Nat) Nat := HashMap.emptyWithCapacity 100
  mapping := mapping.insert (center, center) centerId
  for ((corners', edges), i) in layers.reverse.drop 1 |>.zipIdx do
    let mut corners := corners'
    let d := i + 1
    if i == 0 then
      mapping := mapping.insert (center - d, center - d) corners[0]!
      if nodesOnPath adjacents edges corners[0]! corners[1]! |>.isEmpty then
        mapping := mapping.insert (center - d, center + d) corners[2]!
        mapping := mapping.insert (center + d, center - d) corners[3]!
        mapping := mapping.insert (center + d, center + d) corners[1]!
        corners := #[corners[0]!, corners[2]!, corners[3]!, corners[1]!]
      else if nodesOnPath adjacents edges corners[0]! corners[2]! |>.isEmpty then
        mapping := mapping.insert (center - d, center + d) corners[1]!
        mapping := mapping.insert (center + d, center - d) corners[3]!
        mapping := mapping.insert (center + d, center + d) corners[2]!
        corners := #[corners[0]!, corners[1]!, corners[3]!, corners[2]!]
      else if nodesOnPath adjacents edges corners[0]! corners[3]! |>.isEmpty then
        mapping := mapping.insert (center - d, center + d) corners[1]!
        mapping := mapping.insert (center + d, center - d) corners[2]!
        mapping := mapping.insert (center + d, center + d) corners[3]!
        corners := #[corners[0]!, corners[1]!, corners[2]!, corners[3]!]
    else
      corners := topologicalMapping adjacents center i mapping corners
      mapping := mapping.insert (center - d, center - d) corners[0]!
      mapping := mapping.insert (center - d, center + d) corners[1]!
      mapping := mapping.insert (center + d, center - d) corners[2]!
      mapping := mapping.insert (center + d, center + d) corners[3]!
    if edges.any (fun n ↦ n == targetId || n <= 3) then
      for (e, o)
          in nodesOnPath adjacents edges corners[0]! corners[1]! |>.zipIdx.take (2 * d - 1) do
        mapping := mapping.insert (center - d, center - d + 1 + o) e
      for (e, o)
          in nodesOnPath adjacents edges corners[2]! corners[3]! |>.zipIdx.take (2 * d - 1) do
        mapping := mapping.insert (center + d, center - d + 1 + o) e
      for (e, o)
          in nodesOnPath adjacents edges corners[0]! corners[2]! |>.zipIdx.take (2 * d - 1) do
        mapping := mapping.insert (center - d + 1 + o, center - d) e
      for (e, o)
          in nodesOnPath adjacents edges corners[1]! corners[3]! |>.zipIdx.take (2 * d - 1) do
        mapping := mapping.insert (center - d + 1 + o, center + d) e
  let mut picks := #[(0, 0), (0, 0), (0, 0)]
  for (p, id) in mapping do
    if #[1, 2, 3].contains id then
      picks := picks.set! (id - 1) p
  -- dbg s!"{picks.toList}" 0
  -- match rules and g
  for s
      in #[
        ((1, 0), (0, 1)),
        ((1, 0), (0, -1)),
        ((-1, 0), (0, 1)),
        ((-1, 0), (0, -1)),
        ((0, 1), (1, 0)),
        ((0, 1), (-1, 0)),
        ((0, -1), (1, 0)),
        ((0, -1), (-1, 0))
      ] do
    let ai := s.fst.fst * picks[0]!.fst + s.fst.snd * picks[0]!.snd - rules[0]!.fst
    let aj := s.snd.fst * picks[0]!.fst + s.snd.snd * picks[0]!.snd - rules[0]!.snd
    let bi := s.fst.fst * picks[1]!.fst + s.fst.snd * picks[1]!.snd - rules[1]!.fst
    let bj := s.snd.fst * picks[1]!.fst + s.snd.snd * picks[1]!.snd - rules[1]!.snd
    let ci := s.fst.fst * picks[2]!.fst + s.fst.snd * picks[2]!.snd - rules[2]!.fst
    let cj := s.snd.fst * picks[2]!.fst + s.snd.snd * picks[2]!.snd - rules[2]!.snd
    if ai == bi && ai == ci && aj == bj && aj == cj then
      let p := mapping.toArray.find? (fun (_, id) ↦ id == targetId) |>.getD ((0, 0), 0) |>.fst
      let ti := -ai + s.fst.fst * p.fst + s.fst.snd * p.snd
      let tj := -aj + s.snd.fst * p.fst + s.snd.snd * p.snd
      return s!"\"{ti},{tj}\""
  ""

end Part2

public def solve := AocProblem.config 2026 06 parser.parse Part1.solve Part2.solve

end Y2026.Day06
