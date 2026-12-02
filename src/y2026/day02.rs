//! <https://adventofcode.com/2026/day/2>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::{
        framework::{AdventOfCode, ParseError, aoc},
        // geometric::{Dim2, NeighborIter},
    },
    rustc_data_structures::fx::{FxHashMap, FxHasher},
    serde::Serialize,
    std::{
        cmp::{Ordering, Reverse},
        collections::{BinaryHeap, HashMap},
        hash::BuildHasherDefault,
        mem::swap,
    },
};

const COLOR: [u8; 6] = [b'r', b'o', b'y', b'g', b'b', b'v'];

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct Puzzle {
    program: Vec<u8>,
}

mod parser {
    use winnow::{ModalResult, Parser, ascii::alpha1};

    pub fn parse(s: &mut &str) -> ModalResult<Vec<u8>> {
        alpha1
            .map(|str: &str| str.chars().map(|c| c as u8).collect::<Vec<u8>>())
            .parse_next(s)
    }
}

fn jump_dist(c: u8, pos: usize) -> usize {
    let m = pos % 6;
    let i = COLOR.iter().position(|f| *f == c).expect("impossible");
    if m < i { i - m } else { 6 + i - m }
}

fn jump_distance_at(pos: usize, buffer: &mut [(u8, usize); 6]) {
    for (i, c) in COLOR.iter().enumerate() {
        buffer[i] = (*c, jump_dist(*c, pos));
    }
}

#[aoc(2026, 2)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.program = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let mut dist = 0;
        for c in self.program.iter() {
            dist += jump_dist(*c, dist);
        }
        dist
    }
    fn part2(&mut self) -> Self::Output1 {
        let mut dist = 0;
        let mut actions: HashMap<u8, usize> = HashMap::new();
        HashMap::<usize, usize, BuildHasherDefault<FxHasher>>::default();
        for a in self.program.iter() {
            *actions.entry(*a).or_default() += 1;
        }
        let mut dists: [(u8, usize); 6] = [(0, 0); 6];
        while actions.values().any(|c| *c > 0) {
            jump_distance_at(dist, &mut dists);
            dists.sort_by_cached_key(|(_, n)| Reverse(*n));
            for (a, n) in dists.iter() {
                if let Some(e) = actions.get_mut(a) {
                    if *e > 0 {
                        dist += *n;
                        *e -= 1;
                        break;
                    }
                }
            }
        }
        dist
    }
}
