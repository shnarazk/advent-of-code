module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator

namespace Y2026.Day05

open Std

inductive Op where
  | A (arg : Nat)
  | M (arg : Nat)
  | D (arg : Nat)
  | T (f t : Nat)
  | Oct
  | Bksp
deriving BEq, Hashable, Repr

def Op.exec (op : Op) (reg : Nat) :=
  match op with
    | A n => n
    | M n => n
    | D n => n
    | T f t => f + t
    | Oct => reg
    | Bksp => reg

abbrev Input := Array Op

namespace parser

open WinnowParsers
open Std.Internal.Parsec
open Std.Internal.Parsec.String

def parse_a := Op.A <$> (pstring "[" *> number <* pstring "]")

#guard AoCParser.parse parse_a "[33]" == some (Op.A 33)

def parse_m := Op.M <$> (pstring "[*" *> number <* pstring "]")
def parse_d : Parser Op := Op.D <$> (pstring "[/" *> number <* pstring "]")
def parse_t : Parser Op := do
  let a ← pstring "[" *> number <* pstring "->"
  let b ← number <* pstring "]"
  return (Op.T a b)
def parse_oct : Parser Op := (fun _ ↦ Op.Oct) <$> pstring "[oct]"
def parse_bksp : Parser Op := (fun _ ↦ Op.Bksp) <$> pstring "[bksp]"
def parse_op : Parser Op := do
  (attempt parse_a)
    <|> (attempt parse_m)
    <|> (attempt parse_d)
    <|> (attempt parse_t)
    <|> (attempt parse_oct)
    <|> parse_bksp

#guard AoCParser.parse parse_op "[3->5]" == some (Op.T 3 5)

def parse : String → Option Input := AoCParser.parse (separated parse_op whitespaces)

end parser

namespace Part1

def expand (ops : Array Op) (level init : Nat) (set : HashSet Nat)
    : HashSet Nat := Id.run do
  if level >= 3 then return set
  let mut set := set
  for op in ops do
    let val := op.exec init
    set := set.insert val
  set

def solve (exp : Input) : Nat := Id.run do
  let mut set : HashSet Nat := HashSet.emptyWithCapacity 1000
  set := expand exp 0 0 set
  set.iter.sum

end Part1

namespace Part2

def solve (_ : Input) : Nat := Id.run do 0

end Part2

public def solve := AocProblem.config 2026 05 parser.parse Part1.solve Part2.solve

end Y2026.Day05
