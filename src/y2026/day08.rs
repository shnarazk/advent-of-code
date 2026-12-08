//! <https://adventofcode.com/2026/day/8>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::{
        framework::{AdventOfCode, ParseError, aoc_at},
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

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct Puzzle {
    seed: Vec<char>,
    start: usize,
    length: usize,
}

mod parser {
    use {
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_seed(s: &mut &str) -> ModalResult<String> {
        seq!(_: "Seed: ", alpha1)
            .map(|(s,): (&str,)| s.to_string())
            .parse_next(s)
    }
    fn parse_password(s: &mut &str) -> ModalResult<(usize, usize)> {
        seq!(_: "Password start: ", parse_usize, _:"\nPassword length: ", parse_usize).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<(String, (usize, usize))> {
        seq!(parse_seed, _:"\n", parse_password).parse_next(s)
    }
}

#[aoc_at(2026, 8)]
impl AdventOfCode for Puzzle {
    type Output1 = String;
    type Output2 = String;
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        let input = parser::parse(&mut input)?;
        self.seed = input.0.chars().collect();
        self.start = input.1.0;
        self.length = input.1.1;
        dbg!(&self);
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let len = self.start + self.length;
        let mut s = self.seed.clone();
        for i in 0.. {
            if s.len() >= len {
                break;
            }
            for d in 0..i + 1 {
                s.push(s[i * 2 - d]);
            }
            // dbg!(&s);
        }
        s.iter()
            .skip(self.start - 1)
            .take(self.length)
            .collect::<String>()
    }
    fn part2(&mut self) -> Self::Output2 {
        // let mut _: FxHashMap<_, _> = HashMap::<_, _, BuildHasherDefault<FxHasher>>::default();
        2.to_string()
    }
}
