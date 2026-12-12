//! <https://adventofcode.com/2026/day/12>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::{
        framework::{AdventOfCode, ParseError, aoc},
        // geometric::{Dim2, NeighborIter},
    },
    // rayon::prelude::*,
    rustc_data_structures::fx::{FxHashMap, FxHasher},
    serde::Serialize,
    std::{
        cmp::{Ordering, Reverse},
        collections::{BinaryHeap, HashMap},
        hash::BuildHasherDefault,
        mem::swap,
    },
};

type MR = Vec<Vec<char>>;
type MM = Vec<Vec<bool>>;

#[derive(Clone, Debug, Default)]
pub struct Puzzle {
    unit: usize,
    line: Vec<(char, MR, MM)>,
    hashmap: HashMap<char, (MR, MM)>,
}

impl Puzzle {
    fn get_maze(&self, level: usize, i: usize) -> char {
        let mut n: (usize, usize) = (i, level);
        let mut indices: Vec<(usize, usize)> = Vec::new();
        for _ in 0..8 {
            indices.push((n.0 % 8, n.1 % 8));
            n = (n.0 / 8, n.1 / 8);
        }
        indices.reverse();
        let mut c = 'T';
        for (i, j) in indices.iter() {
            c = self.hashmap[&c].0[*i][*j];
        }
        c
    }
}

mod parser {
    use {
        super::{MM, MR},
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, alphanumeric1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_room_name(s: &mut &str) -> ModalResult<char> {
        seq!(_:"Room \"", alpha1, _:"\":")
            .map(|(s,): (&str,)| s.chars().next().unwrap())
            .parse_next(s)
    }
    fn parse_room_recursive_mode(s: &mut &str) -> ModalResult<MR> {
        separated(1.., alphanumeric1, newline)
            .map(|v: Vec<&str>| v.iter().map(|s| s.chars().collect::<Vec<char>>()).collect())
            .parse_next(s)
    }
    fn parse_room_mundane_mode(s: &mut &str) -> ModalResult<MM> {
        separated(
            1..,
            repeat(1.., one_of(('.', '#')))
                .map(|v: Vec<char>| v.iter().map(|c| *c == '#').collect::<Vec<bool>>()),
            newline,
        )
        .parse_next(s)
    }
    fn parse_room(s: &mut &str) -> ModalResult<(char, MR, MM)> {
        seq!(
            parse_room_name, _: "\n\n",
            parse_room_recursive_mode, _:"\n\n",
            parse_room_mundane_mode
        )
        .parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<(char, MR, MM)>> {
        separated(1.., parse_room, "\n\n\n").parse_next(s)
    }
}

#[aoc(2026, 12)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.line = parser::parse(&mut input)?;
        self.hashmap = self
            .line
            .iter()
            .map(|(a, b, c)| (*a, (b.clone(), c.clone())))
            .collect();
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        self.hashmap = self
            .line
            .iter()
            .map(|(a, b, c)| (*a, (b.clone(), c.clone())))
            .collect();
        1
    }
    fn part2(&mut self) -> Self::Output2 {
        // let mut _: FxHashMap<_, _> = HashMap::<_, _, BuildHasherDefault<FxHasher>>::default();
        2
    }
}
