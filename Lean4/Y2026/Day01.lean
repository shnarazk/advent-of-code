module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator

namespace Y2026.Day01

open Std

/-- The input data. -/
structure Input where
  occurs : HashMap Nat Nat
deriving BEq, Repr

instance : ToString Input where toString self := s!"{self.occurs.toList}"

def Input.new (v : Array Nat) : Input := Id.run do
  let occurs : HashMap Nat Nat := v.iter.fold
    (fun h n ↦ h.alter n (fun o ↦ o.unwrapOr 0 + 1 |> some))
    (HashMap.emptyWithCapacity 100)
  Input.mk occurs

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parse : String → Option Input := AoCParser.parse parser
  where
    parser : Parser Input := Input.new <$> separated number eol

#guard AoCParser.parse number "123" == some 123

end parser

namespace Part1

def solve (data : Input) : Nat := Id.run do
  let mut v : Array (Nat × Nat) := data.occurs.toArray
  v := v.qsort (·.snd > ·.snd)
  v.take 3 |>.map (·.fst) |>.iter |>.product

end Part1

namespace Part2

def solve (data : Input) : Nat := Id.run do
  let mut v : Array (Nat × Nat) := data.occurs.toArray
  v := v.qsort (·.snd < ·.snd)
  v.take 3 |>.map (·.fst) |>.iter |>.product

end Part2

public def solve := AocProblem.config 2026 01 parser.parse Part1.solve Part2.solve

end Y2026.Day01
