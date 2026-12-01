//! <https://adventofcode.com/2026/day/1>
use {
    crate::framework::{AdventOfCode, ParseError, aoc},
    rustc_data_structures::fx::{FxHashMap, FxHasher},
    std::{collections::HashMap, hash::BuildHasherDefault},
};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Puzzle {
    line: Vec<(usize, usize)>,
}

mod parser {
    use {
        crate::parser::parse_usize,
        winnow::{ModalResult, Parser, ascii::newline, combinator::separated},
    };

    pub fn parse(s: &mut &str) -> ModalResult<Vec<usize>> {
        separated(1.., parse_usize, newline).parse_next(s)
    }
}

#[aoc(2026, 1)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        let input = parser::parse(&mut input)?;
        let mut occurs: FxHashMap<usize, usize> =
            HashMap::<usize, usize, BuildHasherDefault<FxHasher>>::default();
        for n in input.into_iter() {
            *occurs.entry(n).or_default() += 1;
        }
        self.line = occurs.iter().map(|(n, c)| (*n, *c)).collect();
        self.line.sort_by_key(|(_, count)| *count);
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        self.line
            .iter()
            .skip(self.line.len() - 3)
            .map(|(n, _)| *n)
            .product()
    }
    fn part2(&mut self) -> Self::Output2 {
        self.line.iter().take(3).map(|(n, _)| *n).product()
    }
}
