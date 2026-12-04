//! <https://adventofcode.com/2026/day/4>
use crate::framework::{AdventOfCode, ParseError, aoc};

#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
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
            '?' => Ok(Color::X),
            _ => Err(()),
        }
    }
}

fn evaluate(v: &[Color]) -> usize {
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

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Puzzle {
    line: Vec<Vec<Color>>,
}

mod parser {
    use {
        super::Color,
        winnow::{
            ModalResult, Parser,
            ascii::newline,
            combinator::{repeat, separated},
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
        self.line.iter().map(|l| evaluate(l)).sum::<usize>()
    }
    fn part2(&mut self) -> Self::Output2 {
        evaluate(&self.line.iter().flatten().cloned().collect::<Vec<_>>())
    }
}
