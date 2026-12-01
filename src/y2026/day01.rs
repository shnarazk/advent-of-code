//! <https://adventofcode.com/2026/day/1>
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

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct Puzzle {
    line: Vec<usize>,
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

    fn parse_line(s: &mut &str) -> ModalResult<usize> {
        parse_usize.parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<usize>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc(2026, 1)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.line = parser::parse(&mut input)?;
        dbg!(&self.line);
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let mut occurs: FxHashMap<usize, usize> =
            HashMap::<usize, usize, BuildHasherDefault<FxHasher>>::default();
        for n in &self.line {
            *occurs.entry(*n).or_default() += 1;
        }
        let mut v: Vec<(usize, usize)> = occurs.into_iter().collect();
        v.sort_by_key(|(_, count)| Reverse(*count));
        v.into_iter().take(3).map(|(n, _)| n).product()
    }
    fn part2(&mut self) -> Self::Output2 {
        let mut occurs: FxHashMap<usize, usize> =
            HashMap::<usize, usize, BuildHasherDefault<FxHasher>>::default();
        for n in &self.line {
            *occurs.entry(*n).or_default() += 1;
        }
        let mut v: Vec<(usize, usize)> = occurs.into_iter().collect();
        v.sort_by_key(|(_, count)| *count);
        v.into_iter().take(3).map(|(n, _)| n).product()
    }
}
