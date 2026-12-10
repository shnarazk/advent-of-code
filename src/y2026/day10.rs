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
    for (i, l) in m.iter().enumerate() {
        for (j, r) in l.iter().enumerate() {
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
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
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
        let mut to_visit: BinaryHeap<State> = BinaryHeap::new();
        let mut visited: HashSet<State> = HashSet::new();
        while let Some(state) = to_visit.pop() {
            for dir in DIRECTIONS.iter() {
                let mut s = state.clone();
                s.path.push(*dir);
                to_visit.push(s);
            }
            visited.insert(state);
        }
        2
    }
}

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct State {
    path: Vec<Direction>,
    positions: Vec<(usize, usize)>,
    cost: usize,
}

impl State {
    fn set_cost(&mut self, grid: &[Vec<Region>]) {
        self.cost = self
            .positions
            .iter()
            .map(|p| distance_to_shelter(grid, *p))
            .sum();
    }
}

fn distance_to_shelter(mapping: &[Vec<Region>], start: (usize, usize)) -> usize {
    let height = mapping.len();
    let width = mapping[0].len();
    let mut grid: Vec<Vec<Option<usize>>> = mapping
        .iter()
        .map(|l| vec![None; l.len()])
        .collect::<Vec<_>>();
    grid[start.0][start.1] = Some(0);
    loop {
        for (i, l) in mapping.iter().enumerate() {
            for (j, r) in l.iter().enumerate() {
                if mapping[i][j] != Region::Crystal && grid[i][j].is_none() {
                    grid[i][j] = (i, j)
                        .iter4(&(height, width))
                        .filter_map(|p| grid[p.0][p.1])
                        .min()
                        .map(|d| d + 1);
                }
                if mapping[i][j] == Region::Shelter
                    && let Some(d) = grid[i][j]
                {
                    return dbg!(d);
                }
            }
        }
    }
}
