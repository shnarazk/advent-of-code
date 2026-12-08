//! <https://adventofcode.com/2026/day/8>
use crate::framework::{AdventOfCode, ParseError, aoc_at};

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Puzzle {
    seed: Vec<char>,
    start: usize,
    length: usize,
}

mod parser {
    use {
        crate::parser::parse_usize,
        winnow::{ModalResult, Parser, ascii::alpha1, combinator::seq},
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
        }
        s.iter()
            .skip(self.start - 1)
            .take(self.length)
            .collect::<String>()
    }
    fn part2(&mut self) -> Self::Output2 {
        self.start += 100000000000000;
        let seed_len = self.seed.len();
        let mut total_len = 0;
        let mut segment_starts: Vec<usize> = vec![];
        for copy_len in 1_usize.. {
            segment_starts.push(total_len);
            total_len += copy_len;
            if total_len > self.start + self.length - seed_len {
                break;
            }
        }
        segment_starts.push(total_len);
        let mut ret: Vec<char> = Vec::new();
        for i in 0..self.length {
            let mut p = self.start - 1 + i;
            while seed_len <= p {
                // note index == segment length
                let index = segment_starts
                    .iter()
                    .position(|s| *s > p - seed_len)
                    .unwrap();
                let offset = p - segment_starts[index - 1] - seed_len;
                p = index + index - 2 - offset;
            }
            ret.push(self.seed[p]);
        }
        ret.iter().collect::<String>()
    }
}
