//! <https://adventofcode.com/2026/day/2>
use crate::framework::{AdventOfCode, ParseError, aoc};

const COLOR: [u8; 6] = *b"roygbv";

#[derive(Clone, Debug, Default)]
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

const JUMP_TABLE: [[(usize, usize); 6]; 6] = [
    [(0, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)],
    [(1, 6), (0, 5), (5, 4), (4, 3), (3, 2), (2, 1)],
    [(2, 6), (1, 5), (0, 4), (5, 3), (4, 2), (3, 1)],
    [(3, 6), (2, 5), (1, 4), (0, 3), (5, 2), (4, 1)],
    [(4, 6), (3, 5), (2, 4), (1, 3), (0, 2), (5, 1)],
    [(5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)],
];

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
        let mut actions: [usize; 6] = [0; 6];
        for c in self.program.iter() {
            actions[COLOR.iter().position(|a| *a == *c).unwrap()] += 1;
        }
        while actions.iter().any(|c| *c > 0) {
            for (i, n) in JUMP_TABLE[dist % 6].iter() {
                if actions[*i] > 0 {
                    dist += *n;
                    actions[*i] -= 1;
                    break;
                }
            }
        }
        dist
    }
}
