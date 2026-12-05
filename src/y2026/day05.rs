//! <https://adventofcode.com/2026/day/5>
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
        collections::{BinaryHeap, HashMap, HashSet},
        hash::BuildHasherDefault,
        mem::swap,
    },
};

#[derive(Clone, Debug, Eq, PartialEq)]
enum Op {
    A(usize),
    M(usize),
    D(usize),
    T(usize, usize),
    OCT,
    BKSP,
}

impl Op {
    fn exec(&self, reg: usize) -> usize {
        match self {
            Op::A(n) => {
                let digits = n.ilog10() + 1;
                reg * 10_usize.pow(digits) + n
            }
            Op::M(n) => reg * n,
            Op::D(n) => reg / n,
            Op::T(from, to) => {
                let str = reg.to_string();
                let f = from.to_string().chars().next().unwrap();
                let t = to.to_string().chars().next().unwrap();
                str.chars()
                    .map(|c| if c == f { t } else { c })
                    .collect::<String>()
                    .parse::<usize>()
                    .unwrap()
            }
            Op::OCT => {
                let mut val = reg;
                let mut ret = 0;
                let mut d = 1;
                while val > 0 {
                    let l = val % 8;
                    ret += l * d;
                    d *= 10;
                    val /= 8;
                }
                ret
            }
            Op::BKSP => {
                if reg < 10 {
                    0
                } else {
                    reg / 10
                }
            }
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Puzzle {
    line: Vec<Op>,
}

mod parser {
    use {
        super::Op,
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_a(s: &mut &str) -> ModalResult<Op> {
        seq!(_: "[", parse_usize, _:"]")
            .map(|(n,)| Op::A(n))
            .parse_next(s)
    }
    fn parse_m(s: &mut &str) -> ModalResult<Op> {
        seq!(_: "[*", parse_usize, _:"]")
            .map(|(n,)| Op::M(n))
            .parse_next(s)
    }
    fn parse_d(s: &mut &str) -> ModalResult<Op> {
        seq!(_: "[/", parse_usize, _:"]")
            .map(|(n,)| Op::D(n))
            .parse_next(s)
    }
    fn parse_t(s: &mut &str) -> ModalResult<Op> {
        seq!(_: "[", parse_usize, _:"->", parse_usize, _:"]")
            .map(|(a, b)| Op::T(a, b))
            .parse_next(s)
    }
    fn parse_oct(s: &mut &str) -> ModalResult<Op> {
        seq!(_: "[oct]").map(|_| Op::OCT).parse_next(s)
    }
    fn parse_bksp(s: &mut &str) -> ModalResult<Op> {
        seq!(_: "[bksp]").map(|_| Op::BKSP).parse_next(s)
    }
    fn parse_op(s: &mut &str) -> ModalResult<Op> {
        alt((parse_a, parse_m, parse_d, parse_t, parse_oct, parse_bksp)).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Op>> {
        separated(1.., parse_op, space1).parse_next(s)
    }
}

#[aoc(2026, 5)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.line = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let mut results: HashSet<usize> = HashSet::new();
        expands1(0, 0, &self.line, &mut results);
        results.iter().sum()
    }
    fn part2(&mut self) -> Self::Output2 {
        let mut results: HashSet<usize> = HashSet::new();
        expands2(0, 0, &self.line, &mut results);
        results.iter().sum()
    }
}

fn expands1(level: usize, val: usize, list: &[Op], result: &mut HashSet<usize>) {
    if level == 3 {
        return;
    }
    for op in list.iter() {
        let v = op.exec(val);
        result.insert(v);
        expands1(level + 1, v, list, result);
    }
}

fn expands2(level: usize, val: usize, list: &[Op], result: &mut HashSet<usize>) {
    for op in list.iter() {
        let v = op.exec(val);
        if v > 9999 || result.contains(&v) {
            continue;
        }
        result.insert(v);
        expands2(level + 1, v, list, result);
    }
}
