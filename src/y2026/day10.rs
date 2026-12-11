//! <https://adventofcode.com/2026/day/10>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::{
        framework::{AdventOfCode, ParseError, aoc},
        geometric::{DIR4, DIRECTIONS, Direction, NeighborIter, neighbors},
    },
    rustc_data_structures::fx::{FxHashMap, FxHasher},
    serde::Serialize,
    std::{
        cmp::{Ordering, Reverse},
        collections::{BinaryHeap, HashMap, HashSet},
        hash::BuildHasherDefault,
        mem::swap,
    },
    winnow::error::{ContextError, ErrMode, Needed},
};

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Region {
    #[default]
    Path,
    Crystal,
    Robot,
    Shelter,
}

impl TryFrom<char> for Region {
    type Error = ErrMode<ContextError>;

    fn try_from(value: char) -> Result<Self, Self::Error> {
        match value {
            '.' => Ok(Region::Path),
            '#' => Ok(Region::Crystal),
            '@' => Ok(Region::Robot),
            'S' => Ok(Region::Shelter),
            _ => Err(ErrMode::Incomplete(Needed::Unknown)),
        }
    }
}

impl Region {
    fn as_char(&self) -> char {
        match self {
            Region::Path => '.',
            Region::Crystal => '#',
            Region::Robot => '@',
            Region::Shelter => 'S',
        }
    }
}

fn dump_map(m: &[Vec<Region>]) {
    for l in m.iter() {
        for r in l.iter() {
            print!("{}", r.as_char());
        }
        println!();
    }
}

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Puzzle {
    maps: Vec<(Vec<Vec<Region>>, Vec<(usize, usize)>)>,
}

mod parser {
    use {
        super::Region,
        winnow::{
            ModalResult, Parser,
            ascii::newline,
            combinator::{repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_tile(s: &mut &str) -> ModalResult<Region> {
        one_of(b".#@S")
            .parse_next(s)
            .and_then(|c| Region::try_from(c))
    }
    fn parse_line(s: &mut &str) -> ModalResult<Vec<Region>> {
        repeat(1.., parse_tile).parse_next(s)
    }
    pub fn parse_map(s: &mut &str) -> ModalResult<Vec<Vec<Region>>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Vec<Vec<Region>>>> {
        separated(1.., parse_map, seq!(newline, newline)).parse_next(s)
    }
}

fn collect_robots(m: &[Vec<Region>]) -> Vec<(usize, usize)> {
    let mut ret: Vec<(usize, usize)> = Vec::new();
    for (i, l) in m.iter().enumerate() {
        for (j, r) in l.iter().enumerate() {
            if *r == Region::Robot {
                ret.push((i, j));
            }
        }
    }
    ret
}

#[aoc(2026, 10)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        let maps = parser::parse(&mut input)?;
        self.maps = maps
            .into_iter()
            .map(|m| {
                let r = collect_robots(&m);
                (m, r)
            })
            .collect::<Vec<_>>();
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        self.maps
            .iter()
            .map(|(m, rs)| {
                rs.iter()
                    .map(|pos| distance_to_shelter(m, *pos))
                    .sum::<usize>()
            })
            .product::<usize>()
    }
    fn part2(&mut self) -> Self::Output2 {
        self.maps
            .iter()
            .map(|(grid, pos)| {
                let mut start = State {
                    positions: pos.clone(),
                    ..Default::default()
                };
                let dist_table = distance_table(grid, pos);
                let n = pos.len();
                start.set_distance(&dist_table);
                start.set_cost(n);
                let mut to_visit: BinaryHeap<Reverse<State>> = BinaryHeap::new();
                let mut c = start.cost;
                to_visit.push(Reverse(start));
                let mut visited: HashSet<Vec<(usize, usize)>> = HashSet::new();
                while let Some(Reverse(state)) = to_visit.pop() {
                    for dir in DIRECTIONS.iter() {
                        let mut s = state.clone();
                        s.shift(dir, grid, &dist_table, n);
                        if s.distance == 0 {
                            return dbg!(s.path.len());
                        }
                        if !visited.contains(&s.positions) {
                            if s.cost < c {
                                c = dbg!(s.cost);
                            }
                            to_visit.push(Reverse(s));
                        }
                    }
                    visited.insert(state.positions);
                }
                1
            })
            .product::<usize>()
    }
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
struct State {
    path: Vec<Direction>,
    positions: Vec<(usize, usize)>,
    distance: usize,
    cost: usize,
}

impl PartialOrd for State {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cost.cmp(&other.cost))
    }
}

impl Ord for State {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost.cmp(&other.cost)
    }
}

impl State {
    fn shift(&mut self, dir: &Direction, grid: &[Vec<Region>], dists: &[Vec<usize>], n: usize) {
        self.move_to(dir, grid);
        self.set_distance(dists);
        self.set_cost(n);
    }
    fn set_cost(&mut self, n: usize) {
        self.cost = n * self.path.len();
        self.cost += self.distance;
    }
    fn set_distance(&mut self, dists: &[Vec<usize>]) {
        self.distance = self.positions.iter().map(|p| dists[p.0][p.1]).sum();
    }
    fn move_to(&mut self, dir: &Direction, grid: &[Vec<Region>]) {
        self.path.push(*dir);
        let d = dir.as_vec2();
        for pos in self.positions.iter_mut() {
            let p = (
                (pos.0 as isize + d.0) as usize,
                (pos.1 as isize + d.1) as usize,
            );
            if grid[p.0][p.1] != Region::Crystal {
                *pos = p;
            }
        }
    }
}

fn distance_table(mapping: &[Vec<Region>], starts: &[(usize, usize)]) -> Vec<Vec<usize>> {
    let height = mapping.len();
    let width = mapping[0].len();
    mapping
        .iter()
        .enumerate()
        .map(|(i, l)| {
            l.iter()
                .enumerate()
                .map(|(j, _)| distance_to_shelter(mapping, (i, j)))
                .collect::<Vec<usize>>()
        })
        .collect::<Vec<_>>()
}

fn distance_to_shelter(mapping: &[Vec<Region>], start: (usize, usize)) -> usize {
    let height = mapping.len();
    let width = mapping[0].len();
    if mapping[start.0][start.1] == Region::Crystal {
        return usize::MAX;
    }
    let mut grid: Vec<Vec<Option<usize>>> = mapping
        .iter()
        .map(|l| vec![None; l.len()])
        .collect::<Vec<_>>();
    grid[start.0][start.1] = Some(0);
    loop {
        for (i, l) in mapping.iter().enumerate() {
            for (j, r) in l.iter().enumerate() {
                if r != &Region::Crystal && grid[i][j].is_none() {
                    grid[i][j] = (i, j)
                        .iter4(&(height, width))
                        .filter_map(|p| grid[p.0][p.1])
                        .min()
                        .map(|d| d + 1);
                }
                if mapping[i][j] == Region::Shelter
                    && let Some(d) = grid[i][j]
                {
                    return d;
                }
            }
        }
    }
}
