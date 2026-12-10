//! <https://adventofcode.com/2026/day/9>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::{
        framework::{AdventOfCode, ParseError, aoc},
        geometric::{
            DIRECTIONS, Dim2,
            Direction::{self, SOUTH, WEST},
            GeometricMath,
        },
    },
    bitflags::bitflags,
    rustc_data_structures::fx::{FxHashMap, FxHasher},
    std::{
        cmp::{Ordering, Reverse},
        collections::{BinaryHeap, HashMap, HashSet, VecDeque},
        hash::BuildHasherDefault,
        mem::swap,
    },
    winnow::error::{ContextError, ErrMode, Needed},
};

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Tile {
    /// obstruction
    #[default]
    Obs,
    /// damaged trace
    Dmg,
    /// vertical trace
    Ver,
    /// horizontal trace
    Hor,
    /// corner trace to below and right
    Cbr,
    /// corner trace to below and left
    Cbl,
    /// corner trace to above and right
    Car,
    /// corner trace to above and right
    Cal,
}

impl TryFrom<char> for Tile {
    type Error = ErrMode<ContextError>;

    fn try_from(value: char) -> Result<Self, Self::Error> {
        match value {
            '#' => Ok(Tile::Obs),
            '.' => Ok(Tile::Dmg),
            '|' => Ok(Tile::Ver),
            '-' => Ok(Tile::Hor),
            'F' => Ok(Tile::Cbr),
            '7' => Ok(Tile::Cbl),
            'L' => Ok(Tile::Car),
            'J' => Ok(Tile::Cal),
            _ => Err(ErrMode::Incomplete(Needed::Unknown)),
        }
    }
}

impl Tile {
    fn as_char(&self) -> char {
        match self {
            Tile::Obs => '#',
            Tile::Dmg => '.',
            Tile::Ver => '|',
            Tile::Hor => '-',
            Tile::Cbr => 'F',
            Tile::Cbl => '7',
            Tile::Car => 'L',
            Tile::Cal => 'J',
        }
    }
    fn entering_direction(&self) -> Direction {
        match self {
            Tile::Obs => unreachable!(),
            Tile::Dmg => unreachable!(),
            Tile::Ver => Direction::SOUTH,
            Tile::Hor => Direction::EAST,
            Tile::Cbr => Direction::NORTH,
            Tile::Cbl => Direction::NORTH,
            Tile::Car => Direction::SOUTH,
            Tile::Cal => Direction::SOUTH,
        }
    }
    fn to_cost(&self) -> usize {
        match self {
            Tile::Obs => 0,
            Tile::Dmg => 0,
            Tile::Ver => 2,
            Tile::Hor => 3,
            Tile::Cbr => 5,
            Tile::Cbl => 7,
            Tile::Car => 11,
            Tile::Cal => 13,
        }
    }
    fn invalid(&self, pos: (isize, isize), grid: &HashMap<(isize, isize), Tile>) -> bool {
        if *self != Tile::Dmg {
            return false;
        }
        let mut neighbors: [isize; 4] = [0; 4];
        // upper
        match grid.get(&(pos.0 - 1, pos.1)) {
            None | Some(Tile::Obs) | Some(Tile::Hor) | Some(Tile::Car) | Some(Tile::Cal) => {
                neighbors[0] = -1
            }
            Some(Tile::Ver) | Some(Tile::Cbr) | Some(Tile::Cbl) => neighbors[0] = 1,
            _ => (),
        }
        match grid.get(&(pos.0 + 1, pos.1)) {
            None | Some(Tile::Obs) | Some(Tile::Hor) | Some(Tile::Cbr) | Some(Tile::Cbl) => {
                neighbors[1] = -1
            }
            Some(Tile::Ver) | Some(Tile::Car) | Some(Tile::Cal) => neighbors[1] = 1,
            _ => (),
        }
        match grid.get(&(pos.0, pos.1 - 1)) {
            None | Some(Tile::Obs) | Some(Tile::Ver) | Some(Tile::Cbl) | Some(Tile::Cal) => {
                neighbors[2] = -1
            }
            Some(Tile::Hor) | Some(Tile::Cbr) | Some(Tile::Car) => neighbors[2] = 1,
            _ => (),
        }
        match grid.get(&(pos.0, pos.1 + 1)) {
            None | Some(Tile::Obs) | Some(Tile::Ver) | Some(Tile::Cbr) | Some(Tile::Car) => {
                neighbors[3] = -1
            }
            Some(Tile::Hor) | Some(Tile::Cbl) | Some(Tile::Cal) => neighbors[3] = 1,
            _ => (),
        }
        neighbors.iter().filter(|n| **n == -1).count() > 2
            || neighbors.iter().filter(|n| **n == 1).count() > 2
    }
    fn change(&self, pos: (isize, isize), grid: &HashMap<(isize, isize), Tile>) -> Option<Tile> {
        if *self != Tile::Dmg {
            return None;
        }
        let mut neighbors: [isize; 4] = [0; 4];
        // upper
        match grid.get(&(pos.0 - 1, pos.1)) {
            None | Some(Tile::Obs) | Some(Tile::Hor) | Some(Tile::Car) | Some(Tile::Cal) => {
                neighbors[0] = -1
            }
            Some(Tile::Ver) | Some(Tile::Cbr) | Some(Tile::Cbl) => neighbors[0] = 1,
            _ => (),
        }
        match grid.get(&(pos.0 + 1, pos.1)) {
            None | Some(Tile::Obs) | Some(Tile::Hor) | Some(Tile::Cbr) | Some(Tile::Cbl) => {
                neighbors[1] = -1
            }
            Some(Tile::Ver) | Some(Tile::Car) | Some(Tile::Cal) => neighbors[1] = 1,
            _ => (),
        }
        match grid.get(&(pos.0, pos.1 - 1)) {
            None | Some(Tile::Obs) | Some(Tile::Ver) | Some(Tile::Cbl) | Some(Tile::Cal) => {
                neighbors[2] = -1
            }
            Some(Tile::Hor) | Some(Tile::Cbr) | Some(Tile::Car) => neighbors[2] = 1,
            _ => (),
        }
        match grid.get(&(pos.0, pos.1 + 1)) {
            None | Some(Tile::Obs) | Some(Tile::Ver) | Some(Tile::Cbr) | Some(Tile::Car) => {
                neighbors[3] = -1
            }
            Some(Tile::Hor) | Some(Tile::Cbl) | Some(Tile::Cal) => neighbors[3] = 1,
            _ => (),
        }
        // If there's just two unrechables, I must transform
        // If there's just two rechable, I must transform
        match neighbors {
            [-1, 0, -1, 0] | [0, 1, 0, 1] | [-1, 1, -1, 1] => Some(Tile::Cbr),
            [0, -1, 0, -1] | [1, 0, 1, 0] => Some(Tile::Cal),
            [-1, 0, 0, -1] | [0, 1, 1, 0] => Some(Tile::Cbl),
            [0, -1, -1, 0] | [1, 0, 0, 1] => Some(Tile::Car),
            [1, 1, 0, 0]
            | [0, 0, -1, -1]
            | [1, 1, -1, 0]
            | [0, 1, -1, -1]
            | [1, 0, -1, -1]
            | [1, 1, -1, -1]
            | [1, 1, 0, -1] => Some(Tile::Ver),
            [0, 0, 1, 1] | [-1, -1, 1, 0] | [-1, -1, 0, 1] | [-1, -1, 1, 1] | [-1, -1, 0, 0] => {
                Some(Tile::Hor)
            }
            [0, -1, 1, -1] | [1, -1, 0, -1] | [1, -1, 1, 0] | [1, 0, 1, -1] | [1, -1, 1, -1] => {
                Some(Tile::Cal)
            }
            [-1, 0, 1, -1] | [0, 1, 1, -1] | [-1, 1, 1, 0] | [-1, 1, 0, -1] => Some(Tile::Cbl),
            [0, -1, -1, 1] | [1, -1, -1, 0] | [1, -1, 0, 1] | [1, 0, -1, 1] | [1, -1, -1, 1] => {
                Some(Tile::Car)
            }
            [-1, 1, -1, 0] | [-1, 0, -1, 1] | [-1, 1, 0, 1] | [0, 1, -1, 1] => Some(Tile::Cbr),
            [0, -1, 1, 1] | [-1, 0, 1, 1] => Some(Tile::Hor),
            [-1, 1, 1, -1] => Some(Tile::Cbl),
            _ if neighbors.iter().filter(|n| **n == -1).count() == 3 => None,
            _ if neighbors.iter().filter(|n| **n == -1).count() == 1
                && neighbors.iter().filter(|n| **n == 1).count() == 1 =>
            {
                None
            }
            _ if neighbors.iter().filter(|n| **n == 0).count() >= 3 => None,
            _ => {
                // dbg!(neighbors);
                // unimplemented!()
                None
            }
        }
    }
}

bitflags! {
    /// Set of the tile kinds
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct TileDomain: u8 {
        const VER = 0b0000_0001;
        const HOR = 0b0000_0010;
        const CBR = 0b0000_0100;
        const CBL = 0b0000_1000;
        const CAR = 0b0001_0000;
        const CAL = 0b0010_0000;
    }
}

/// Each trace shape: its domain bit, the directions it connects (bit `d` set means
/// direction `d`, with N=0, E=1, S=2, W=3), and the `Tile` it is printed as.
const SHAPES: [(TileDomain, u8, Tile); 6] = [
    (TileDomain::VER, 0b0101, Tile::Ver), // N, S
    (TileDomain::HOR, 0b1010, Tile::Hor), // E, W
    (TileDomain::CBR, 0b0110, Tile::Cbr), // S, E
    (TileDomain::CBL, 0b1100, Tile::Cbl), // S, W
    (TileDomain::CAR, 0b0011, Tile::Car), // N, E
    (TileDomain::CAL, 0b1001, Tile::Cal), // N, W
];

/// Row and column offsets for the directions N, E, S, W.
const DIRS: [(isize, isize); 4] = [(-1, 0), (0, 1), (1, 0), (0, -1)];

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
enum Cell {
    #[default]
    Obstacle,
    Trace(TileDomain),
}

// Flat index: `row * width + col`.
type Pos = usize;

#[derive(Clone, Copy, Debug)]
struct Grid {
    width: usize,
    height: usize,
}

/// Undo record: the value a cell had before it was changed.
#[derive(Clone, Copy, Debug)]
struct TrailEntry {
    pos: Pos,
    old: Cell,
}

/// One DFS decision point.
#[derive(Clone, Copy, Debug)]
struct Frame {
    /// The cell chosen for branching.
    pos: Pos,
    /// Trail length before this decision, so backtracking can roll back to it.
    mark: usize,
    /// Shapes not yet tried for `pos`.
    untried: TileDomain,
}

/// Search state. `cells` is the domain table; `trail` and `frames` make it undoable.
#[derive(Debug)]
struct Search {
    grid: Grid,
    cells: Vec<Cell>,
    trail: Vec<TrailEntry>,
    frames: Vec<Frame>,
    /// Cells whose domain just changed; transient, used only during propagation.
    queue: VecDeque<Pos>,
    /// Number of trace cells (non-obstacles); a loop must cover all of them.
    total: usize,
}

impl Search {
    fn new(puzzle: &Puzzle) -> Self {
        let width = (puzzle.to_right + 1) as usize;
        let height = (puzzle.to_bottom + 1) as usize;
        let mut cells = vec![Cell::Obstacle; width * height];
        for (&(r, c), tile) in &puzzle.tiles {
            cells[r as usize * width + c as usize] = match tile {
                Tile::Obs => Cell::Obstacle,
                Tile::Dmg => Cell::Trace(TileDomain::all()),
                t => Cell::Trace(SHAPES.iter().find(|s| s.2 == *t).unwrap().0),
            };
        }
        let total = cells.iter().filter(|c| matches!(c, Cell::Trace(_))).count();
        Search {
            grid: Grid { width, height },
            cells,
            trail: Vec::new(),
            frames: Vec::new(),
            queue: VecDeque::new(),
            total,
        }
    }

    /// Neighbour of `p` in direction `d`, or `None` past the board edge.
    fn neighbor(&self, p: Pos, d: usize) -> Option<Pos> {
        let (w, h) = (self.grid.width as isize, self.grid.height as isize);
        let (r, c) = (p as isize / w, p as isize % w);
        let (nr, nc) = (r + DIRS[d].0, c + DIRS[d].1);
        if (0..h).contains(&nr) && (0..w).contains(&nc) {
            Some((nr * w + nc) as usize)
        } else {
            None
        }
    }

    /// The connections of a cell whose domain is a single shape.
    fn fixed_mask(&self, p: Pos) -> Option<u8> {
        match self.cells[p] {
            Cell::Obstacle => None,
            Cell::Trace(dom) => SHAPES.iter().find(|s| s.0 == dom).map(|s| s.1),
        }
    }

    /// Whether a neighbour `n`, seen from direction `d`, can meet a connection that is `want`.
    /// Obstacles and the board edge have no connections.
    fn supported(&self, n: Option<Pos>, d: usize, want: bool) -> bool {
        match n.map(|q| self.cells[q]) {
            Some(Cell::Trace(dom)) => SHAPES
                .iter()
                .any(|&(bit, mask, _)| dom.contains(bit) && ((mask >> d) & 1 == 1) == want),
            _ => !want,
        }
    }

    /// Shapes in `dom` that every neighbour can match (arc consistency for cell `p`).
    fn revise(&self, p: Pos, dom: TileDomain) -> TileDomain {
        let mut keep = dom;
        for &(bit, mask, _) in SHAPES.iter() {
            if !dom.contains(bit) {
                continue;
            }
            let consistent = (0..4).all(|d| {
                let want = (mask >> d) & 1 == 1;
                self.supported(self.neighbor(p, d), (d + 2) % 4, want)
            });
            if !consistent {
                keep.remove(bit);
            }
        }
        keep
    }

    /// Overwrites a cell, recording the old value on the trail.
    fn set(&mut self, p: Pos, cell: Cell) {
        self.trail.push(TrailEntry { pos: p, old: self.cells[p] });
        self.cells[p] = cell;
    }

    /// Rolls back every change made after the trail had length `mark`.
    fn undo_to(&mut self, mark: usize) {
        for e in self.trail.drain(mark..).rev() {
            self.cells[e.pos] = e.old;
        }
        self.queue.clear();
    }

    /// Runs the queue until no domain changes. Returns `false` on a contradiction.
    fn propagate(&mut self) -> bool {
        while let Some(p) = self.queue.pop_front() {
            let Cell::Trace(dom) = self.cells[p] else {
                continue;
            };
            let next = self.revise(p, dom);
            if next == dom {
                continue;
            }
            if next.is_empty() {
                self.queue.clear();
                return false;
            }
            self.set(p, Cell::Trace(next));
            for d in 0..4 {
                if let Some(q) = self.neighbor(p, d) {
                    if matches!(self.cells[q], Cell::Trace(_)) {
                        self.queue.push_back(q);
                    }
                }
            }
        }
        true
    }

    fn propagate_all(&mut self) -> bool {
        for p in 0..self.cells.len() {
            if matches!(self.cells[p], Cell::Trace(_)) {
                self.queue.push_back(p);
            }
        }
        self.propagate()
    }

    /// `false` if a fully fixed cycle exists that does not cover every trace cell.
    fn loops_ok(&self) -> bool {
        let mut visited = vec![false; self.cells.len()];
        for start in 0..self.cells.len() {
            if visited[start] {
                continue;
            }
            let Some(mask) = self.fixed_mask(start) else {
                continue;
            };
            // Walk forward from `start` until the chain ends or returns to `start`.
            let mut cur = start;
            let mut out = mask.trailing_zeros() as usize;
            let mut len = 0;
            loop {
                visited[cur] = true;
                len += 1;
                let Some(next) = self.neighbor(cur, out) else {
                    break;
                };
                let back = (out + 2) % 4;
                let Some(next_mask) = self.fixed_mask(next) else {
                    break;
                };
                if (next_mask >> back) & 1 == 0 {
                    break;
                }
                if next == start {
                    if len != self.total {
                        return false;
                    }
                    break;
                }
                if visited[next] {
                    break;
                }
                cur = next;
                out = (next_mask & !(1 << back)).trailing_zeros() as usize;
            }
        }
        true
    }

    /// Directions a cell may still connect to, as the union over its candidate shapes.
    fn possible_dirs(&self, p: Pos) -> u8 {
        match self.cells[p] {
            Cell::Obstacle => 0,
            Cell::Trace(dom) => SHAPES
                .iter()
                .filter(|s| dom.contains(s.0))
                .fold(0, |acc, s| acc | s.1),
        }
    }

    /// `false` if the possible links no longer connect all trace cells into one piece.
    fn connected_ok(&self) -> bool {
        let Some(start) = self.cells.iter().position(|c| matches!(c, Cell::Trace(_))) else {
            return true;
        };
        let mut visited = vec![false; self.cells.len()];
        let mut stack = vec![start];
        visited[start] = true;
        let mut count = 0;
        while let Some(p) = stack.pop() {
            count += 1;
            let dirs = self.possible_dirs(p);
            for d in 0..4 {
                if (dirs >> d) & 1 == 0 {
                    continue;
                }
                let Some(q) = self.neighbor(p, d) else {
                    continue;
                };
                let back = (d + 2) % 4;
                if !visited[q] && (self.possible_dirs(q) >> back) & 1 == 1 {
                    visited[q] = true;
                    stack.push(q);
                }
            }
        }
        count == self.total
    }

    /// Structural checks that every search node must pass.
    fn consistent(&self) -> bool {
        self.loops_ok() && self.connected_ok()
    }

    /// The undetermined cell with the fewest candidates (ties: first in row-major order).
    fn pick_branch(&self) -> Option<(Pos, TileDomain)> {
        let mut best: Option<(u32, Pos, TileDomain)> = None;
        for (p, cell) in self.cells.iter().enumerate() {
            let Cell::Trace(dom) = *cell else {
                continue;
            };
            let n = dom.bits().count_ones();
            if n > 1 && best.is_none_or(|(b, _, _)| n < b) {
                best = Some((n, p, dom));
            }
        }
        best.map(|(_, p, dom)| (p, dom))
    }

    /// Depth-first search with trail-based undo. Returns `true` when every cell is fixed
    /// and the fixed connections form one loop through all trace cells.
    fn solve(&mut self) -> bool {
        let mut ok = self.propagate_all() && self.consistent();
        loop {
            if ok {
                match self.pick_branch() {
                    None => return true,
                    Some((pos, untried)) => self.frames.push(Frame {
                        pos,
                        mark: self.trail.len(),
                        untried,
                    }),
                }
            }
            // Take the next untried shape of the innermost frame; pop exhausted frames.
            loop {
                let Some(top) = self.frames.last().copied() else {
                    return false;
                };
                self.undo_to(top.mark);
                let Some(&(bit, _, _)) = SHAPES.iter().find(|s| top.untried.contains(s.0)) else {
                    self.frames.pop();
                    continue;
                };
                self.frames.last_mut().unwrap().untried.remove(bit);
                self.set(top.pos, Cell::Trace(bit));
                self.queue.push_back(top.pos);
                ok = self.propagate() && self.consistent();
                break;
            }
        }
    }

    fn to_tiles(&self) -> HashMap<(isize, isize), Tile> {
        let w = self.grid.width;
        self.cells
            .iter()
            .enumerate()
            .map(|(p, cell)| {
                let pos = ((p / w) as isize, (p % w) as isize);
                let tile = match cell {
                    Cell::Obstacle => Tile::Obs,
                    Cell::Trace(dom) => SHAPES
                        .iter()
                        .find(|s| s.0 == *dom)
                        .map_or(Tile::Dmg, |s| s.2),
                };
                (pos, tile)
            })
            .collect()
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Puzzle {
    // tiles: Vec<Vec<Tile>>,
    tiles: HashMap<(isize, isize), Tile>,
    to_right: isize,
    to_bottom: isize,
    start_from: (isize, isize),
    start_dir: Direction,
    filled: usize,
}

impl PartialOrd for Puzzle {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.filled.cmp(&other.filled))
    }
}

impl Ord for Puzzle {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.filled.cmp(&other.filled)
    }
}

impl Puzzle {
    fn dump(&self) {
        let max_i = self.tiles.iter().map(|(p, _)| p.0).max().unwrap();
        let max_j = self.tiles.iter().map(|(p, _)| p.1).max().unwrap();
        for i in 0..=max_i {
            for j in 0..=max_j {
                if let Some(t) = self.tiles.get(&(i, j)) {
                    print!("{}", t.as_char());
                } else {
                    print!(" ");
                }
            }
            println!();
        }
    }
    fn set_priority(&mut self) {
        self.filled = self.tiles.iter().filter(|(_, t)| **t != Tile::Dmg).count();
    }
    fn evaluate(&self) -> usize {
        self.tiles
            .iter()
            .map(|(p, t)| (p.0 + p.1 * 1000 + 1) as usize * t.to_cost())
            .sum::<usize>()
    }
    fn broken(&self) -> bool {
        self.tiles.iter().any(|(p, t)| t.invalid(*p, &self.tiles))
    }
    /// filled and single looped
    /// - Err(false) : there's a small cycle; no chance to reach the goal
    /// - Err(true) : found the solution
    /// - Ok(path_length) : continue to search
    fn looping(&self, progress: &mut usize) -> Result<(usize, (isize, isize)), bool> {
        self.looping_from(self.start_from, self.start_dir, progress)
        // .or_else(|| self.looping_from((0, 0), Direction::NORTH, progress))
        // .or_else(|| self.looping_from((0, self.to_right), Direction::NORTH, progress))
        // .or_else(|| self.looping_from((self.to_bottom, 0), Direction::SOUTH, progress))
        // .or_else(|| {
        //     self.looping_from((self.to_bottom, self.to_right), Direction::SOUTH, progress)
        // })
    }
    fn looping_from(
        &self,
        start: (isize, isize),
        dir: Direction,
        progress: &mut usize,
    ) -> Result<(usize, (isize, isize)), bool> {
        // if !self.tiles.iter().all(|(_, t)| *t != Tile::Dmg) {
        //     return None;
        // }
        // check single looped
        let mut p = start;
        let mut d: Direction = dir;
        let mut visited: HashSet<(isize, isize)> = HashSet::new();
        for steps in 1.. {
            // dbg!(p);
            match self.tiles.get(&p).expect("impossible") {
                Tile::Obs => unreachable!(),
                Tile::Dmg => {
                    if *progress < steps {
                        dbg!(steps);
                        *progress = steps;
                    }
                    return Ok((steps, p));
                }
                Tile::Ver if d == Direction::NORTH => p = p.add(d.as_vec2()),
                Tile::Ver if d == Direction::SOUTH => p = p.add(d.as_vec2()),
                Tile::Hor if d == Direction::EAST => p = p.add(d.as_vec2()),
                Tile::Hor if d == Direction::WEST => p = p.add(d.as_vec2()),
                Tile::Cbr if d == Direction::NORTH => {
                    d = Direction::EAST;
                    p = p.add(d.as_vec2());
                }
                Tile::Cbr if d == Direction::WEST => {
                    d = Direction::SOUTH;
                    p = p.add(d.as_vec2());
                }
                Tile::Cbl if d == Direction::NORTH => {
                    d = Direction::WEST;
                    p = p.add(d.as_vec2());
                }
                Tile::Cbl if d == Direction::EAST => {
                    d = Direction::SOUTH;
                    p = p.add(d.as_vec2());
                }
                Tile::Car if d == Direction::SOUTH => {
                    d = Direction::EAST;
                    p = p.add(d.as_vec2());
                }
                Tile::Car if d == Direction::WEST => {
                    d = Direction::NORTH;
                    p = p.add(d.as_vec2());
                }
                Tile::Cal if d == Direction::SOUTH => {
                    d = Direction::WEST;
                    p = p.add(d.as_vec2());
                }
                Tile::Cal if d == Direction::EAST => {
                    d = Direction::NORTH;
                    p = p.add(d.as_vec2());
                }
                t => {
                    self.dump();
                    dbg!(p, t, d);
                    unreachable!()
                }
            }
            if p == start {
                let diff = self.tiles.len()
                    - self.tiles.iter().filter(|(_, t)| **t == Tile::Obs).count()
                    - steps;
                return Err(diff == 0);
            }
            if visited.contains(&p) {
                return Err(false);
            }
            visited.insert(p);
        }
        unreachable!()
    }
    fn candidate_positions(&self) -> Vec<(isize, isize)> {
        let mut cands: Vec<(isize, isize)> = Vec::new();
        for (p, t) in self.tiles.iter() {
            if *t != Tile::Dmg {
                continue;
            }
            cands.push(*p);
        }
        cands.sort();
        cands.truncate(1);
        cands
    }
    fn change2(&self, pos: (isize, isize)) -> Vec<Tile> {
        assert_eq!(self.tiles.get(&pos).unwrap(), &Tile::Dmg);
        let mut neighbors: [isize; 4] = [0; 4];
        // upper
        match self.tiles.get(&(pos.0 - 1, pos.1)) {
            None | Some(Tile::Obs) | Some(Tile::Hor) | Some(Tile::Car) | Some(Tile::Cal) => {
                neighbors[0] = -1
            }
            Some(Tile::Ver) | Some(Tile::Cbr) | Some(Tile::Cbl) => neighbors[0] = 1,
            _ => (),
        }
        match self.tiles.get(&(pos.0 + 1, pos.1)) {
            None | Some(Tile::Obs) | Some(Tile::Hor) | Some(Tile::Cbr) | Some(Tile::Cbl) => {
                neighbors[1] = -1
            }
            Some(Tile::Ver) | Some(Tile::Car) | Some(Tile::Cal) => neighbors[1] = 1,
            _ => (),
        }
        match self.tiles.get(&(pos.0, pos.1 - 1)) {
            None | Some(Tile::Obs) | Some(Tile::Ver) | Some(Tile::Cbl) | Some(Tile::Cal) => {
                neighbors[2] = -1
            }
            Some(Tile::Hor) | Some(Tile::Cbr) | Some(Tile::Car) => neighbors[2] = 1,
            _ => (),
        }
        match self.tiles.get(&(pos.0, pos.1 + 1)) {
            None | Some(Tile::Obs) | Some(Tile::Ver) | Some(Tile::Cbr) | Some(Tile::Car) => {
                neighbors[3] = -1
            }
            Some(Tile::Hor) | Some(Tile::Cbl) | Some(Tile::Cal) => neighbors[3] = 1,
            _ => (),
        }
        match neighbors {
            _ if neighbors.iter().filter(|n| **n == 1).count() >= 3 => vec![],
            [0, 0, 0, 0] => vec![
                Tile::Ver,
                Tile::Hor,
                Tile::Cbr,
                Tile::Cbl,
                Tile::Car,
                Tile::Cal,
            ],
            [0, 0, -1, 0] => vec![Tile::Ver, Tile::Cbr, Tile::Car],
            [0, 0, 0, 1] => vec![Tile::Hor, Tile::Cbr, Tile::Car],
            [0, 0, 0, -1] => vec![Tile::Ver, Tile::Cbl, Tile::Cal],
            [0, 0, 1, 0] => vec![Tile::Hor, Tile::Cbl, Tile::Cal],
            [-1, 0, 0, 0] => vec![Tile::Hor, Tile::Cbr, Tile::Cbl],
            [0, 1, 0, 0] => vec![Tile::Ver, Tile::Cbr, Tile::Cbl],
            [0, -1, 0, 0] => vec![Tile::Hor, Tile::Car, Tile::Cal],
            [1, 0, 0, 0] => vec![Tile::Ver, Tile::Car, Tile::Cal],
            [1, 0, -1, 0] => vec![Tile::Ver, Tile::Car],
            [0, 1, 0, -1] => vec![Tile::Ver, Tile::Cbl],
            [0, 1, -1, 0] => vec![Tile::Ver, Tile::Cbr],
            [1, 0, 0, -1] => vec![Tile::Ver, Tile::Cal],
            [-1, 0, 1, 0] => vec![Tile::Hor, Tile::Cbl],
            [-1, 0, 0, 1] => vec![Tile::Hor, Tile::Cbr],
            [0, -1, 1, 0] => vec![Tile::Hor, Tile::Cal],
            [0, 0, 1, -1] => vec![Tile::Cbl, Tile::Cal],
            [1, -1, 0, 0] => vec![Tile::Cal, Tile::Car],
            [-1, 1, 0, 0] => vec![Tile::Cbl, Tile::Cbr],
            [0, -1, 0, 1] => vec![Tile::Hor, Tile::Car],
            [0, 0, -1, 1] => vec![Tile::Cbr, Tile::Car],
            // _ if neighbors.iter().filter(|n| **n == 0).count() < 3 => {
            //     dbg!(neighbors);
            //     // unreachable!()
            //     vec![]
            // }
            _ => {
                dbg!(neighbors);
                unreachable!()
            }
        }
    }
}

mod parser {
    use {
        super::Tile,
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_tile(s: &mut &str) -> ModalResult<Tile> {
        one_of(b".#|-|F7LJ")
            .parse_next(s)
            .and_then(|c| Tile::try_from(c))
    }
    fn parse_line(s: &mut &str) -> ModalResult<Vec<Tile>> {
        repeat(1.., parse_tile).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Vec<Tile>>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc(2026, 9)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        let tiles = parser::parse(&mut input)?;
        self.to_bottom = tiles.len() as isize - 1;
        self.to_right = tiles[0].len() as isize - 1;
        for (i, l) in tiles.iter().enumerate() {
            for (j, t) in l.iter().enumerate() {
                self.tiles.insert((i as isize, j as isize), *t);
            }
        }
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let mut updated = true;
        while updated {
            updated = false;
            let mut mapping = self.tiles.clone();
            for (p, t) in self.tiles.iter() {
                if let Some(c) = t.change(*p, &mapping) {
                    updated = true;
                    mapping.insert(*p, c);
                } else {
                    mapping.insert(*p, *t);
                }
                // mapping.insert(*p, t.change(*p, &mapping).unwrap_or(*t));
            }
            self.tiles = mapping;
        }
        self.evaluate()
    }
    fn part2(&mut self) -> Self::Output2 {
        let mut search = Search::new(self);
        if !search.solve() {
            panic!("no single loop covers every trace");
        }
        self.tiles = search.to_tiles();
        self.evaluate()
    }
}
