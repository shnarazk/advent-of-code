module

public import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic

namespace Y2026.Day02

open Std

inductive Color where
  | R
  | O
  | Y
  | G
  | B
  | V
deriving BEq, Hashable, Repr

instance : ToString Color where
toString c := match c with
  | .R => "r"
  | .O => "o"
  | .Y => "y"
  | .G => "g"
  | .B => "b"
  | .V => "v"

#guard Color.R == Color.R

instance : Coe Color Nat where
coe c := match c with
  | .R => 0
  | .O => 1
  | .Y => 2
  | .G => 3
  | .B => 4
  | .V => 5

#guard (↑ Color.G : Nat) == 3

instance : Coe Char Color where
coe c := match c with
  | 'r' => .R
  | 'o' => .O
  | 'y' => .Y
  | 'g' => .G
  | 'b' => .B
  | 'v' => .V
  | _ => .R

#guard (↑ 'g' : Color) == Color.G

abbrev Input := Array Color

def jumpDistance (c : Color) (pos : Nat) : Nat :=
  let m : Nat := pos % 6
  let i : Nat := ↑ c
  if m < i then i - m else 6 + i - m

#guard jumpDistance Color.G 3 == 6

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parse : String → Option Input := AoCParser.parse parser
  where
    parser : Parser Input := do
      (·.chars.map (fun (c : Char) ↦ (↑ c : Color)) |>.toArray) <$> alphabets

#guard parse "rgb" == some #[.R, .G, .B]

end parser

namespace Part1

def solve (input : Input) : Nat := Id.run do
  let mut dist : Nat := 0
  for c in input do dist := dist + jumpDistance c dist
  return dist

end Part1

namespace Part2

def jumpTable (pos : Nat) : Array (Nat × Nat) :=
  #[.R, .O, .Y, .G, .B, .V].map (fun (c : Color) ↦ ((↑ c : Nat), jumpDistance c pos))

def solve (input : Input) : Nat := Id.run do
  let mut actions : Vector Nat 6 :=  #v[0, 0, 0, 0, 0, 0]
  for c in input do actions := actions.modify (↑ c) (· + 1)
  let mut dist : Nat := 0
  while actions.any (· > 0) do
    let v := jumpTable dist |>.qsort (·.snd > ·.snd)
    for (a, d) in v do
      if actions[a]! > 0 then
        actions := actions.modify a (· - 1)
        dist := dist + d
        break
  dist

end Part2

public def solve := AocProblem.config 2026 02 parser.parse Part1.solve Part2.solve

end Y2026.Day02
