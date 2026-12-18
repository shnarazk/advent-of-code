module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
public import «AoC».Vec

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
  separated (repeated ((· = '.') <$> (pchar '.' <|> pchar '#'))) eol

def parse_maze : Parser Input := do
  Input.mk <$> (parse_room_id <* eol <* eol) <*> (parse_recursive_map <* eol <* eol)
    <*> parse_mundane_map

def parse : String → Option (Array Input) := AoCParser.parse (separated parser (eol <* eol <* eol))
where
  parser : Parser Input := parse_maze

end parser

namespace Part1

open Dim2

/-
-------
The description implies an 8 layered grid network.
But we can use an strong assumption: **all grids have only 4 connecting ports**.
Therefore the solution comes from not layered but iterated shortest path searches.
-------
-/

/--
A high-level grid representation achieved by Dijkstra's algorithm
- port → port ↦ ℕ
- 6 elements: N ↔ S, N ↔ W, N ↔ E, S ↔ W, S ↔ E, W ↔ E
-/
abbrev Cell := HashMap (Dir × Dir) (Option Nat)

def mundaneGridToCell (map : Rect Bool) : Cell := Id.run do
  let unit : Int := map.height / 2
  let doors := #[(0, unit), (unit, 2 * unit), (2 * unit, unit), (unit, 0)]
  let mut cell : Cell := HashMap.emptyWithCapacity 4
  for (b, i) in doors.take 3 |>.zipIdx do
    assert! map.validIndex? b
    assert! map[b]!
    let mut to_visit : List Vec₂ := [b]
    let mut dists : Rect (Option Nat) := map.map (fun (_ : Bool) ↦ none)
    dists := dists.set b (some 1)
    while to_visit != [] do
      let node := to_visit.head!
      to_visit := to_visit.tail!
      let newCost := dists[node]!.getD 0 + 1
      for d' in Dir.fourNeighbors do
        let n' := node + d'
        if map.validIndex? n' && map[n']! && dists[n']!.getD (newCost + 1) > newCost then
          dists := dists.set n' (some newCost)
          to_visit := to_visit ++ [n']
    for (e, j) in doors.zipIdx.drop (i + 1) do
      let db := Dir.fourDirs[i]?.getD Dir.N
      let de := Dir.fourDirs[j]?.getD Dir.N
      cell := cell.insert (db, de) dists[e]! |>.insert (de, db) dists[e]!
  cell

def solve (rooms : Array Input) : Nat := Id.run do
  let mut _mapping : HashMap (Nat × Char) Cell := HashMap.emptyWithCapacity 1000
  for r in rooms do
    let x := mundaneGridToCell (Rect.of2DMatrix r.mundane_map)
    return dbg s!"{x.toArray}" 0
  dbg "aa:{rooms.size}" 122

end Part1

namespace Part2

def solve (_ : Array Input) : String := "\"Completed 2026!\""

end Part2

public def solve := AocProblem.config 2026 12 parser.parse Part1.solve Part2.solve

end Y2026.Day12
