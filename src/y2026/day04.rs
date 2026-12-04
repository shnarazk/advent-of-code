//! <https://adventofcode.com/2026/day/4>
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

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Color {
    #[default]
    X,
    R,
    O,
    Y,
    G,
    B,
    V,
}

impl TryFrom<char> for Color {
    type Error = ();
    fn try_from(value: char) -> Result<Self, Self::Error> {
        match value {
            'r' => Ok(Color::R),
            'o' => Ok(Color::O),
            'y' => Ok(Color::Y),
            'g' => Ok(Color::G),
            'b' => Ok(Color::B),
            'v' => Ok(Color::V),
            _ => Ok(Color::X),
        }
    }
}

fn evaluate(v: &Vec<Color>) -> usize {
    let len: usize = v.len();
    'shift: for size in 1_usize..=len {
        let mut p: Vec<Color> = vec![Color::default(); size];
        for (i, c) in v.iter().enumerate() {
            if *c == Color::default() {
                continue;
            }
            if p[i % size] == *c {
                continue;
            }
            if p[i % size] == Color::default() {
                p[i % size] = *c;
                continue;
            }
            continue 'shift;
        }
        return size;
    }
    0
}

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Puzzle {
    line: Vec<Vec<Color>>,
}

mod parser {
    use {
        super::Color,
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_line(s: &mut &str) -> ModalResult<Vec<Color>> {
        repeat(
            1..,
            one_of(('r', 'o', 'y', 'g', 'b', 'v', '?')).map(|c: char| Color::try_from(c).unwrap()),
        )
        .parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Vec<Color>>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc(2026, 4)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.line = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        self.line.iter().map(evaluate).sum::<usize>()
    }
    fn part2(&mut self) -> Self::Output2 {
        evaluate(&self.line.iter().cloned().flatten().collect::<Vec<_>>())
    }
}
