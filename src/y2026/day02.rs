//! <https://adventofcode.com/2026/day/2>
use {
    crate::framework::{AdventOfCode, ParseError, aoc},
    std::cmp::Reverse,
};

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

fn jump_distance_at(pos: usize, buffer: &mut [(usize, usize); 6]) {
    for (i, c) in COLOR.iter().enumerate() {
        buffer[i] = (i, jump_dist(*c, pos));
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
        let mut actions: [usize; 6] = [0; 6];
        for c in self.program.iter() {
            actions[match *c {
                b'r' => 0,
                b'o' => 1,
                b'y' => 2,
                b'g' => 3,
                b'b' => 4,
                b'v' => 5,
                _ => unreachable!(),
            }] += 1;
        }
        let mut dists: [(usize, usize); 6] = [(0, 0); 6];
        while actions.iter().any(|c| *c > 0) {
            jump_distance_at(dist, &mut dists);
            dists.sort_by_cached_key(|(_, n)| Reverse(*n));
            for (i, n) in dists.iter() {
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
