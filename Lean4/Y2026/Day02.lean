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

/- By observation, you will find the pattern on the sequence -/
def jumpTable (pos : Nat) : Array (Nat × Nat) :=
  match pos % 6 with
    | 0 => #[(0, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)]
    | 1 => #[(1, 6), (0, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
    | 2 => #[(2, 6), (1, 5), (0, 4), (5, 3), (4, 2), (3, 1)]
    | 3 => #[(3, 6), (2, 5), (1, 4), (0, 3), (5, 2), (4, 1)]
    | 4 => #[(4, 6), (3, 5), (2, 4), (1, 3), (0, 2), (5, 1)]
    | 5 => #[(5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)]
    | _ => #[]

def solve (input : Input) : Nat := Id.run do
  let mut actions : Vector Nat 6 :=  #v[0, 0, 0, 0, 0, 0]
  for c in input do actions := actions.modify (↑ c) (· + 1)
  let mut dist : Nat := 0
  while actions.any (· > 0) do
    for (a, d) in jumpTable dist do
      if actions[a]! > 0 then
        actions := actions.modify a (· - 1)
        dist := dist + d
        break
  dist

end Part2

public def solve := AocProblem.config 2026 02 parser.parse Part1.solve Part2.solve

end Y2026.Day02
