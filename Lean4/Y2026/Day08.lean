module

public import Itertools
public import WinnowParsers
public import «AoC».Basic
public import «AoC».Combinator

namespace Y2026.Day08

open Std

/-- The input data. -/
structure Input where
  seed : String
  start : Nat
  length : Nat
deriving BEq, Hashable, Repr

instance : ToString Input where toString s := s!"{s.seed} {s.start} {s.length}"

def Input.password (self : Input) : String := Id.run do
  let seed_len := self.seed.length
  let seed_char := self.seed.chars.toArray
  let mut total_len := 0
  let mut segment_starts : Array Nat := #[]
  for copy_len in 1...self.start do
    segment_starts := segment_starts.push total_len
    total_len := total_len + copy_len
    if total_len > self.start + self.length - seed_len then break
  segment_starts := segment_starts.push total_len
  let mut ret : Array Char := #[]
  for i in 0...self.length do
    let mut p := self.start - 1 + i
    while seed_len <= p do
      let index := segment_starts.findIdx (· > p - seed_len)
      let offset := p - segment_starts[index - 1]! - seed_len
      p := index * 2 - 2 - offset
    ret := ret.push seed_char[p]!
   s!"\"{String.ofList ret.toList}\""

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parse : String → Option Input := AoCParser.parse parser
  where
    parser : Parser Input := do
      let seed ← pstring "Seed: " *> alphabets
      let start ← pstring "\nPassword start: " *> number
      let length ← pstring "\nPassword length: " *> number
      return Input.mk seed start length

end parser

namespace Part1

def solve (input : Input) : String := input.password

end Part1

namespace Part2

def solve (input : Input) : String := { input with start := input.start + 100000000000000 }.password

end Part2

public def solve := AocProblem.config 2026 08 parser.parse Part1.solve Part2.solve

end Y2026.Day08
