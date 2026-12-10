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

    /// Starts from a random assignment of the free cells, removes link conflicts with
    /// single-cell moves, then repeatedly re-solves a small window of free cells exhaustively,
    /// keeping an assignment only if it does not increase the global loop count.
    /// Returns true when the board is one loop with no conflicts.
    fn repair(&mut self, rounds: usize, mut rng: u64) -> bool {
        if !self.propagate_all() {
            return false;
        }
        let mut free: Vec<(Pos, TileDomain)> = Vec::new();
        for p in 0..self.cells.len() {
            if let Cell::Trace(dom) = self.cells[p] {
                if dom.bits().count_ones() > 1 {
                    free.push((p, dom));
                }
            }
        }
        if free.is_empty() {
            return false;
        }
        for &(p, dom) in &free {
            let opts = Self::options(dom);
            self.cells[p] = Cell::Trace(opts[Self::xorshift(&mut rng) as usize % opts.len()]);
        }
        let mut total = self.total_cost() as isize;
        // Phase 1: single-cell min-conflicts until no link disagrees (loops ignored).
        let mut steps = 0;
        while total > 0 && steps < 200_000 {
            steps += 1;
            let mut idx = Self::xorshift(&mut rng) as usize % free.len();
            for _ in 0..100 {
                if self.cost_at(free[idx].0) > 0 {
                    break;
                }
                idx = Self::xorshift(&mut rng) as usize % free.len();
            }
            let (p, dom) = free[idx];
            let before = self.local_cost(p) as isize;
            let b = self.best_shape(p, dom, &mut rng);
            self.cells[p] = Cell::Trace(b);
            total += self.local_cost(p) as isize - before;
        }
        if total != 0 {
            return false;
        }
        let w = self.grid.width;
        let mut loops = self.loop_count();
        const RADIUS: isize = 3;
        const LEAF_CAP: usize = 200;
        for round in 0..rounds {
            if loops == 1 {
                return true;
            }
            let (cp, _) = free[Self::xorshift(&mut rng) as usize % free.len()];
            let (cr, cc) = ((cp / w) as isize, (cp % w) as isize);
            let win: Vec<(Pos, TileDomain)> = free
                .iter()
                .copied()
                .filter(|&(p, _)| {
                    ((p / w) as isize - cr).abs() <= RADIUS && ((p % w) as isize - cc).abs() <= RADIUS
                })
                .collect();
            let saved: Vec<Cell> = win.iter().map(|&(p, _)| self.cells[p]).collect();
            let mut decided = vec![true; self.cells.len()];
            for &(p, _) in &win {
                decided[p] = false;
            }
            let mut leaves = 0;
            let mut best: (usize, Vec<TileDomain>, usize) = (usize::MAX, Vec::new(), 0);
            self.enumerate(&win, 0, &mut decided, &mut leaves, LEAF_CAP, &mut best, &mut rng);
            if !best.1.is_empty() && best.0 <= loops {
                for (&(p, _), &b) in win.iter().zip(best.1.iter()) {
                    self.cells[p] = Cell::Trace(b);
                }
                loops = best.0;
            } else {
                for (&(p, _), &c) in win.iter().zip(saved.iter()) {
                    self.cells[p] = c;
                }
            }
        }
        false
    }

    /// Exhaustively assigns `win` cells consistently with already-decided neighbours, and
    /// keeps the assignment with the fewest global loops in `best`.
    fn enumerate(
        &mut self,
        win: &[(Pos, TileDomain)],
        i: usize,
        decided: &mut [bool],
        leaves: &mut usize,
        cap: usize,
        best: &mut (usize, Vec<TileDomain>, usize),
        rng: &mut u64,
    ) {
        if *leaves >= cap {
            return;
        }
        if i == win.len() {
            *leaves += 1;
            let loops = self.loop_count();
            let current: Vec<TileDomain> = win
                .iter()
                .map(|&(p, _)| match self.cells[p] {
                    Cell::Trace(b) => b,
                    Cell::Obstacle => TileDomain::empty(),
                })
                .collect();
            if loops < best.0 {
                *best = (loops, current, 1);
            } else if loops == best.0 {
                best.2 += 1;
                if Self::xorshift(rng) as usize % best.2 == 0 {
                    best.1 = current;
                }
            }
            return;
        }
        let (p, dom) = win[i];
        for b in Self::options(dom) {
            self.cells[p] = Cell::Trace(b);
            decided[p] = true;
            let mask = SHAPES.iter().find(|s| s.0 == b).map_or(0, |s| s.1);
            let ok = (0..4).all(|d| {
                let want = (mask >> d) & 1;
                match self.neighbor(p, d) {
                    None => want == 0,
                    Some(q) => {
                        !decided[q] || {
                            let other = self.fixed_mask(q).map_or(0, |qm| (qm >> ((d + 2) % 4)) & 1);
                            want == other
                        }
                    }
                }
            });
            if ok {
                self.enumerate(win, i + 1, decided, leaves, cap, best, rng);
            }
            decided[p] = false;
            if *leaves >= cap {
                break;
            }
        }
    }

    fn xorshift(state: &mut u64) -> u64 {
        let mut x = *state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *state = x;
        x
    }

    /// The single-shape candidates in `dom`.
    fn options(dom: TileDomain) -> Vec<TileDomain> {
        SHAPES.iter().map(|s| s.0).filter(|b| dom.contains(*b)).collect()
    }

    /// Connections that cell `p` is in conflict on: directions where its link and its
    /// neighbour's reciprocal link disagree. Obstacles and the edge count as no link.
    fn cost_at(&self, p: Pos) -> usize {
        let Some(mask) = self.fixed_mask(p) else {
            return 0;
        };
        (0..4)
            .filter(|&d| {
                let want = (mask >> d) & 1;
                let other = self
                    .neighbor(p, d)
                    .and_then(|q| self.fixed_mask(q))
                    .map_or(0, |qm| (qm >> ((d + 2) % 4)) & 1);
                want != other
            })
            .count()
    }

    /// Cost of `p` and its four neighbours: the only terms a change at `p` affects.
    fn local_cost(&self, p: Pos) -> usize {
        let mut s = self.cost_at(p);
        for d in 0..4 {
            if let Some(q) = self.neighbor(p, d) {
                s += self.cost_at(q);
            }
        }
        s
    }

    fn total_cost(&self) -> usize {
        (0..self.cells.len()).map(|p| self.cost_at(p)).sum()
    }

    /// Shape for `p` that minimises its local cost, ties broken at random.
    fn best_shape(&mut self, p: Pos, dom: TileDomain, rng: &mut u64) -> TileDomain {
        let old = self.cells[p];
        let mut best = usize::MAX;
        let mut ties = Vec::new();
        for b in Self::options(dom) {
            self.cells[p] = Cell::Trace(b);
            let c = self.local_cost(p);
            if c < best {
                best = c;
                ties.clear();
            }
            if c == best {
                ties.push(b);
            }
        }
        self.cells[p] = old;
        ties[Self::xorshift(rng) as usize % ties.len()]
    }

    /// Number of cycles in the graph of links that both endpoints agree on.
    fn loop_count(&self) -> usize {
        let mut visited = vec![false; self.cells.len()];
        let mut count = 0;
        for start in 0..self.cells.len() {
            if visited[start] || self.fixed_mask(start).is_none() {
                continue;
            }
            count += 1;
            let mut stack = vec![start];
            visited[start] = true;
            while let Some(x) = stack.pop() {
                let mask = self.fixed_mask(x).unwrap_or(0);
                for d in 0..4 {
                    if (mask >> d) & 1 == 0 {
                        continue;
                    }
                    let Some(q) = self.neighbor(x, d) else {
                        continue;
                    };
                    let Some(qm) = self.fixed_mask(q) else {
                        continue;
                    };
                    if (qm >> ((d + 2) % 4)) & 1 == 1 && !visited[q] {
                        visited[q] = true;
                        stack.push(q);
                    }
                }
            }
        }
        count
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
        for seed in 1..=100 {
            let mut search = Search::new(self);
            if search.repair(2_000, seed) {
                self.tiles = search.to_tiles();
                return self.evaluate();
            }
        }
        panic!("window repair found no single loop in 100 seeds");
    }
}
