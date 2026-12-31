module

public import Itertools
public meta import Itertools
public import WinnowParsers
public meta import WinnowParsers
public import «AoC».Basic
public meta import «AoC».Basic
public import «AoC».Combinator
public import «AoC».Vec

namespace Y2026.Day09

open Std Dim2 Dir

inductive Tile where
  | obs
  | dmg
  | ver
  | hor
  | cbr
  | cbl
  | car
  | cal
deriving BEq, Hashable, Repr

instance : Inhabited Tile where
  default := .obs

instance : Coe Tile Char where
  coe t :=
    match t with
    | .obs => '#'
    | .dmg => '.'
    | .ver => '|'
    | .hor => '-'
    | .cbr => 'F'
    | .cbl => '7'
    | .car => 'L'
    | .cal => 'J'

#guard (↑Tile.obs : Char) == '#'

instance : ToString Tile where
  toString s := s!"{(↑s : Char)}"

instance : Coe Tile Nat where
  coe t :=
    match t with
    | .obs => 0
    | .dmg => 0
    | .ver => 2
    | .hor => 3
    | .cbr => 5
    | .cbl => 7
    | .car => 11
    | .cal => 13

abbrev Grid := Rect Tile
abbrev Dom := Rect (Array Tile)

namespace parser

open WinnowParsers
open Std.Internal.Parsec.String

def parseTile : Parser Tile := do
  mnemonic Tile.obs <|> mnemonic Tile.dmg <|> mnemonic Tile.ver <|> mnemonic Tile.hor
    <|> mnemonic Tile.cbr <|> mnemonic Tile.cbl <|> mnemonic Tile.car <|> mnemonic Tile.cal

def parseLine : Parser (Array Tile) := repeated parseTile
def parseGrid : Parser Grid := Rect.of2DMatrix <$> separated parseLine eol

def parse : String → Option Grid := AoCParser.parse parseGrid

end parser

def Tile.change (self : Tile) (grid : Grid) (pos : Vec₂) : Option Tile := Id.run do
  if self != .dmg then return none
  let mut neighbors : Array Int := #[0, 0, 0, 0]
  -- N
  match grid[pos + Dir.N]? with
  | none | some .obs | some .hor | some .car | some .cal => neighbors := neighbors.set! 0 (-1)
  | some .ver | some .cbr | some .cbl => neighbors := neighbors.set! 0 1
  | some .dmg => ()
  -- S
  match grid[pos + Dir.S]? with
  | none | some .obs | some .hor | some .cbr | some .cbl => neighbors := neighbors.set! 1 (-1)
  | some .ver | some .car | some .cal => neighbors := neighbors.set! 1 1
  | some .dmg => ()
  -- W
  match grid[pos + Dir.W]? with
  | none | some .obs | some .ver | some .cbl | some .cal => neighbors := neighbors.set! 2 (-1)
  | some .hor | some .cbr | some .car => neighbors := neighbors.set! 2 1
  | some .dmg => ()
  -- E
  match grid[pos + Dir.E]? with
  | none | some .obs | some .ver | some .cbr | some .car => neighbors := neighbors.set! 3 (-1)
  | some .hor | some .cbl | some .cal => neighbors := neighbors.set! 3 1
  | some .dmg => ()
  match neighbors with
  | #[-1, 0, -1, 0] | #[0, 1, 0, 1] | #[-1, 1, -1, 1] => some .cbr
  | #[0, -1, 0, -1] | #[1, 0, 1, 0] => some .cal
  | #[-1, 0, 0, -1] | #[0, 1, 1, 0] => some .cbl
  | #[0, -1, -1, 0] | #[1, 0, 0, 1] => some .car
  | #[1, 1, 0, 0]
  | #[0, 0, -1, -1]
  | #[1, 1, -1, 0]
  | #[0, 1, -1, -1]
  | #[1, 0, -1, -1]
  | #[1, 1, -1, -1]
  | #[1, 1, 0, -1] =>
    some .ver
  | #[0, 0, 1, 1] | #[-1, -1, 1, 0] | #[-1, -1, 0, 1] | #[-1, -1, 1, 1] | #[-1, -1, 0, 0] =>
    some .hor
  | #[0, -1, 1, -1] | #[1, -1, 0, -1] | #[1, -1, 1, 0] | #[1, 0, 1, -1] | #[1, -1, 1, -1] =>
    some .cal
  | #[-1, 0, 1, -1] | #[0, 1, 1, -1] | #[-1, 1, 1, 0] | #[-1, 1, 0, -1] =>
    some .cbl
  | #[0, -1, -1, 1] | #[1, -1, -1, 0] | #[1, -1, 0, 1] | #[1, 0, -1, 1] | #[1, -1, -1, 1] =>
    some .car
  | #[-1, 1, -1, 0] | #[-1, 0, -1, 1] | #[-1, 1, 0, 1] | #[0, 1, -1, 1] => some .cbr
  | #[0, -1, 1, 1] | #[-1, 0, 1, 1] => some .hor
  | #[-1, 1, 1, -1] => some .cbl
  | _ => none

def evaluate (g : Grid) : Nat :=
  g.enum.iter.fold (fun acc (p, t) => acc + (p.fst + p.snd * 1000 + 1) * ↑t) 0

def Tile.dirs : Tile → Array Dir
  | .ver => #[.N, .S]
  | .hor => #[.E, .W]
  | .cbr => #[.S, .E]
  | .cbl => #[.S, .W]
  | .car => #[.N, .E]
  | .cal => #[.N, .W]
  | .obs | .dmg => #[]

/-- The six shapes a damaged tile can take -/
def shapes : Array Tile := #[.ver, .hor, .cbr, .cbl, .car, .cal]

/-- Whether a tile links to its neighbor in directions `d`. -/
def Tile.connects (self : Tile) (d : Dir) : Bool := self.dirs.contains d

/-- Return the number of unconnected links at `pos` -/
def cellCost (grid : Grid) (pos : Vec₂) : Nat :=
  if let some t := grid[pos]? then
    t.dirs.filter (fun (dir : Dir) ↦
        if let some t' := grid[pos + dir]? then ! t'.dirs.contains dir.opposite else true)
      |>.size
  else
    0

/-- Unconnected links at `p` when `pos` holds `tile` and the rest of `grid` is unchanged. -/
def cellCostWith (grid : Grid) (pos : Vec₂) (tile : Tile) (p : Vec₂) : Nat :=
  let tileAt (q : Vec₂) : Option Tile := if q == pos then some tile else grid[q]?
  match tileAt p with
  | none => 0
  | some t =>
    (t.dirs.filter fun (dir : Dir) ↦
      match tileAt (p + dir) with
      | some t' => ! t'.dirs.contains dir.opposite
      | none => true).size

/-- Note: this function requires a valid `pos`. It's caller's obligation -/
def localCost (grid : Grid) (pos : Vec₂) (tile : Tile := grid[pos]!) : Nat :=
  cellCostWith grid pos tile pos
    + (Dir.fourDirs.map (fun (d : Dir) ↦ cellCostWith grid pos tile (pos + d))).sum

/-- Shapes at `p` that agree with one neighbour's possible shapes in direction `d`. -/
def supported (t : Tile) (d : Dir) (nbr : Array Tile) : Bool :=
  if t.connects d then
    nbr.any (·.connects d.opposite)
  else
    nbr.any (! ·.connects d.opposite)

/-- One pass: drop shapes that some neighbour's domain cannot support. -/
def revise (dom : Rect (Array Tile)) (openPositions : Array Vec₂) : Rect (Array Tile) :=
  openPositions.foldl
    (fun dom p =>
      let kept :=
        dom[p]!.filter fun t =>
          Dir.fourDirs.all fun d =>
            match dom[p + d]? with
            | none => ! t.connects d
            | some nbr => supported t d nbr
      dom.set p kept)
    dom

def initialDomains (grid : Grid) : Rect (Array Tile) :=
  grid.map fun t => if t == .dmg then shapes else #[t]

def domainSize (dom : Rect (Array Tile)) (openPositions : Array Vec₂) : Nat :=
  openPositions.foldl (fun n p => n + dom[p]!.size) 0

def propagate (dom : Rect (Array Tile)) (openPositions : Array Vec₂)
    : Rect (Array Tile) := Id.run do
  let mut d := dom
  let mut size := domainSize d openPositions
  for _ in 0...openPositions.size * 6 do
    d := revise d openPositions
    let size' := domainSize d openPositions
    if size' == size then break
    size := size'
  d

/-- Shapes at `pos` that achieve the minimal local cost. -/
def bestTiles (grid : Grid) (dom : Rect (Array Tile)) (pos : Vec₂) : Array Tile :=
  let cands := dom[pos]!
  if cands.isEmpty then
    #[]
  else
    let costs := cands.map (localCost grid pos ·)
    let m := costs.foldl min costs[0]!
    (cands.zip costs).filter (·.snd == m) |>.map (·.fst)

/-- Return the total number of unconnected links over the grid -/
def conflicts (grid : Grid) : Nat := grid.enum.iter.map (fun (p, _) ↦ cellCost grid ↑p) |>.sum

def expand (grid : Grid) : Grid := Id.run do
  let mut mapping := grid
  let mut updated : Bool := true
  while updated do
    updated := false
    for (pos, t) in mapping.enum do
      if let some c := t.change mapping pos then
        updated := true
        mapping := mapping.set pos c
  return mapping

/-- Return the number of closed circuits. -/
def loopCount (grid : Grid) : Nat := Id.run do
  let mut kind : Nat := 0
  let mut belongs : Rect (Option Nat) := grid.map (fun k ↦ if k == .obs then some kind else none)
  let starts : Array Vec₂ :=
    grid.enum.filter (fun (_, k) ↦ k != .obs && k != .dmg) |>.map (fun (p, _) ↦ ↑p)
  for start in starts do
    if belongs[start]!.isNone then
      kind := kind + 1
      let mut toVisit := #[start]
      while !toVisit.isEmpty do
        let p := toVisit[toVisit.size - 1]!
        toVisit := toVisit.pop
        if belongs[p]!.isNone then
          belongs := belongs.set p (some kind)
          for q in grid[p]!.dirs.map (fun (d : Dir) ↦ p + d) |>.filter grid.validIndex? do
            toVisit := toVisit.push q
  kind

@[inline]
def solved (grid : Grid) : Bool :=
  conflicts grid == 0 && ! grid.enum.any (·.snd == .dmg) && loopCount grid == 1

/--
Shapes for `p` whose links agree with every already-decided neighbour in `g`.
A `.dmg` neighbour is undecided and imposes no constraint.
-/
def consistentTiles (g : Grid) (dom : Dom) (p : Vec₂) : Array Tile :=
  dom[p]!.filter fun (t : Tile) ↦
    Dir.fourDirs.all fun (d : Dir) ↦
      match g[p + d]? with
      | none => ! t.connects d
      | some .dmg => true
      | some q => t.connects d == q.connects d.opposite

/-- Assign all `openPositions` in order, collecting complete boards until `cap` is reached. -/
partial def allLocalSolutions
    (openPositions : List Vec₂) (g : Grid) (dom : Dom) (acc : Array Grid) (cap : Nat)
    : Array Grid := Id.run do
  if acc.size ≥ cap then return acc
  match openPositions with
  | [] => acc.push g
  | p :: rest =>
    (consistentTiles g dom p).foldl
      (fun acc (t : Tile) ↦ allLocalSolutions rest (g.set p t) dom acc cap)
      acc

/-- Chebyshev distance: the square window used by the Rust code. -/
def distance (a b : Vec₂) : Nat :=
  let d := a - b
  max d.fst.natAbs d.snd.natAbs

/--
Candidate boards: re-solve the free cells within `radius` of `center`, keeping the rest fixed.
-/
def window (grid : Grid) (dom : Dom) (free : Array Vec₂) (center : Vec₂) (radius : Nat := 3)
    : Array Grid := Id.run do
  let cells := free.filter (distance · center ≤ radius)
  let g := cells.foldl (·.set · .dmg) grid
  allLocalSolutions cells.toList g dom #[] 200

/-- One window step: keep the best candidate board if it does not add loops. -/
def windowStep (grid : Grid) (dom : Dom) (free : Array Vec₂) (center : Vec₂) : Grid :=
  let best :=
    (window grid dom free center).foldl
      (fun (acc : Option (Rect Tile × Nat)) g =>
        let l := loopCount g
        match acc with
        | some (_, bl) => if l < bl then some (g, l) else acc
        | none => some (g, l))
      none
  match best with
  | some (g, l) => if l ≤ loopCount grid then g else grid
  | none => grid

/-- Window search: repeat window steps centred on random open positions until `solved`. -/
def windowSearch (grid : Grid) (dom : Dom) (free : Array Vec₂) (seed : Nat) (fuel : Nat)
    : Grid := Id.run do
  let mut g := grid
  let mut gen := mkStdGen seed
  for _ in 0...fuel do
    if solved g then break
    let (idx, gen') := randNat gen 0 (free.size - 1)
    gen := gen'
    g := windowStep g dom free free[idx]!
  g

def minimizeConflicts (grid : Grid) (dom : Dom) (targets : Array Vec₂) (fuel : Nat := 20000)
    : Grid := Id.run do
  let mut gen := mkStdGen
  let mut g := grid
  for _ in 0...fuel do
    if solved g then return g
    let cands := targets.filter (localCost g · > 0)
    if cands.isEmpty then break
    let (idx, gen') := randNat gen 0 (cands.size - 1)
    gen := gen'
    if let some p := cands[idx]? then
      let bests := bestTiles g dom p
      if bests.isEmpty then break
      let (bi, gen') := randNat gen 0 (bests.size - 1)
      gen := gen'
      g := g.set p bests[bi]!
  g

def randomStart (g : Grid) (dom : Dom) (free : Array Vec₂) (seed : Nat) : Grid := Id.run do
  let mut gen := mkStdGen seed
  let mut g := g
  for p in free do
    let cands := dom[p]!
    if cands.isEmpty then continue
    let (i, gen') := randNat gen 0 (cands.size - 1)
    gen := gen'
    g := g.set p cands[i]!
  g

/-- Minimize conflicts, then window search. Retries with new seeds until `solved`. -/
def repair (grid : Grid) (seeds : List Nat) : Option Grid :=
  let g := expand grid
  let dmg : Array Vec₂ := g.enum.filter (·.snd == .dmg) |>.map (·.fst)
  let dom : Dom := propagate (initialDomains g) dmg
  let free := dmg.filter (fun p ↦ dom[p]!.size > 1)
  seeds.findSome? fun seed =>
    let start := minimizeConflicts (randomStart g dom free seed) dom dmg
    if conflicts start != 0 then
      none
    else
      let g' := windowSearch start dom free seed 2000
      if solved g' then
        some g'
      else
        none

namespace Part1

def solve (grid : Grid) : Nat := evaluate (expand grid)

end Part1

namespace Part2

def solve (grid : Grid) : Nat := repair grid (List.range 100) |>.mapOr evaluate 0

end Part2

public def solve := AocProblem.config 2026 09 parser.parse Part1.solve Part2.solve

end Y2026.Day09
