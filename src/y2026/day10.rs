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
        collections::{BinaryHeap, HashMap, HashSet, VecDeque},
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
            .map(|(grid, robots)| min_broadcast_steps(grid, robots))
            .product::<usize>()
    }
}

/// Walkable cells of one region, renumbered densely, with their neighbors and shelter distances.
struct CellGraph {
    /// `next[cell][d]` is the free cell one step from `cell` in `DIRECTIONS[d]`, if there is one.
    next: Vec<[Option<usize>; 4]>,
    /// Steps from each cell to its nearest shelter; `usize::MAX` if no shelter is reachable.
    to_shelter: Vec<usize>,
}

impl CellGraph {
    /// Returns the cell graph and the map from grid coordinates to cell numbers.
    fn new(grid: &[Vec<Region>]) -> (Self, Vec<Vec<Option<usize>>>) {
        let mut id: Vec<Vec<Option<usize>>> = grid.iter().map(|l| vec![None; l.len()]).collect();
        let mut pos: Vec<(usize, usize)> = Vec::new();
        for (i, l) in grid.iter().enumerate() {
            for (j, r) in l.iter().enumerate() {
                if *r != Region::Crystal {
                    id[i][j] = Some(pos.len());
                    pos.push((i, j));
                }
            }
        }
        let next: Vec<[Option<usize>; 4]> = pos
            .iter()
            .map(|&(i, j)| {
                let mut out = [None; 4];
                for (d, dir) in DIRECTIONS.iter().enumerate() {
                    let v = dir.as_vec2();
                    let ni = usize::try_from(i as isize + v.0).ok();
                    let nj = usize::try_from(j as isize + v.1).ok();
                    if let (Some(ni), Some(nj)) = (ni, nj) {
                        out[d] = id.get(ni).and_then(|l| l.get(nj)).copied().flatten();
                    }
                }
                out
            })
            .collect();
        let mut to_shelter = vec![usize::MAX; pos.len()];
        let mut queue = VecDeque::new();
        for (k, &(i, j)) in pos.iter().enumerate() {
            if grid[i][j] == Region::Shelter {
                to_shelter[k] = 0;
                queue.push_back(k);
            }
        }
        while let Some(k) = queue.pop_front() {
            for &n in next[k].iter().flatten() {
                if to_shelter[n] == usize::MAX {
                    to_shelter[n] = to_shelter[k] + 1;
                    queue.push_back(n);
                }
            }
        }
        (Self { next, to_shelter }, id)
    }
}

/// Fewest broadcast instructions after which every robot stands on a shelter.
///
/// A* over the joint robot positions. Each instruction moves every robot one step, so
/// every edge costs 1. The heuristic is the largest distance from any robot to its nearest
/// shelter: no single instruction changes it by more than 1, so it is consistent.
fn min_broadcast_steps(grid: &[Vec<Region>], robots: &[(usize, usize)]) -> usize {
    let (cells, id) = CellGraph::new(grid);
    let n = robots.len();
    let start: Vec<usize> = robots.iter().map(|&(i, j)| id[i][j].unwrap()).collect();
    let bits = (usize::BITS - (cells.next.len().max(2) - 1).leading_zeros()) as usize;
    assert!(n * bits <= u128::BITS as usize, "too many robots to pack into a u128 state");

    let pack = |ps: &[usize]| {
        ps.iter()
            .enumerate()
            .fold(0u128, |key, (i, &p)| key | ((p as u128) << (i * bits)))
    };
    let unpack = |key: u128, ps: &mut [usize]| {
        let mask = (1u128 << bits) - 1;
        for (i, p) in ps.iter_mut().enumerate() {
            *p = ((key >> (i * bits)) & mask) as usize;
        }
    };
    let heuristic = |ps: &[usize]| ps.iter().map(|&p| cells.to_shelter[p]).max().unwrap_or(0);

    let h0 = heuristic(&start);
    assert!(h0 != usize::MAX, "a robot cannot reach any shelter");
    let k0 = pack(&start);
    let mut best: FxHashMap<u128, usize> = FxHashMap::default();
    let mut open: BinaryHeap<Reverse<(usize, usize, u128)>> = BinaryHeap::new();
    best.insert(k0, 0);
    open.push(Reverse((h0, h0, k0)));

    let mut ps = vec![0; n];
    let mut next_ps = vec![0; n];
    while let Some(Reverse((f, h, key))) = open.pop() {
        let g = f - h;
        if best[&key] < g {
            continue; // stale entry: this state was reached more cheaply later
        }
        if h == 0 {
            return g;
        }
        unpack(key, &mut ps);
        for d in 0..4 {
            for (q, &p) in next_ps.iter_mut().zip(&ps) {
                *q = cells.next[p][d].unwrap_or(p);
            }
            let h2 = heuristic(&next_ps);
            if h2 == usize::MAX {
                continue;
            }
            let g2 = g + 1;
            let k2 = pack(&next_ps);
            if best.get(&k2).is_some_and(|&b| b <= g2) {
                continue;
            }
            best.insert(k2, g2);
            open.push(Reverse((g2 + h2, h2, k2)));
        }
    }
    panic!("no broadcast sequence puts every robot on a shelter");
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
