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
    rustc_data_structures::fx::{FxHashMap, FxHasher},
    std::{
        cmp::{Ordering, Reverse},
        collections::{BinaryHeap, HashMap, HashSet},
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
        let mut base = self.clone();
        let _ = base.part1();
        base.set_priority();
        let mut to_visit: BinaryHeap<Puzzle> = BinaryHeap::new();
        to_visit.push(base);
        let mut progress: usize = 0;
        let mut visited: HashSet<usize> = HashSet::new();
        while let Some(p) = to_visit.pop() {
            for loc in p.candidate_positions() {
                for q in p.change2(loc) {
                    let mut p1 = p.clone();
                    p1.tiles.insert(loc, q);
                    p1.start_from = loc;
                    p1.start_dir = q.entering_direction();
                    let _ = p1.part1();
                    if p1.broken() {
                        continue;
                    }
                    match p1.looping(&mut progress) {
                        Ok((n, p)) => {
                            p1.filled = n;
                            let sig = p1.evaluate();
                            if visited.contains(&sig) {
                                continue;
                            }
                            // visited.insert(sig);
                            to_visit.push(p1);
                            if 100_000 < to_visit.len() {
                                panic!();
                            }
                        }
                        Err(false) => continue,
                        Err(true) => {
                            p1.dump();
                            return p1.evaluate();
                        }
                    }
                }
            }
        }
        unreachable!()
    }
}
