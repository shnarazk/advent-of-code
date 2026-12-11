//! <https://adventofcode.com/2026/day/11>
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
        collections::{BinaryHeap, HashMap, HashSet},
        hash::BuildHasherDefault,
        mem::swap,
    },
};

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
enum Arg {
    #[default]
    Acc,
    Lit(isize),
}

impl Arg {
    fn fetch(&self, acc: isize) -> isize {
        match self {
            Arg::Acc => acc,
            Arg::Lit(n) => *n,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Cond {
    Lt(isize),
    Gt(isize),
}

impl Cond {
    fn check(&self, acc: isize) -> bool {
        match self {
            Cond::Lt(n) => acc < *n,
            Cond::Gt(n) => acc > *n,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Inst {
    Add(Arg, Arg, Option<Cond>),
    Sub(Arg, Arg, Option<Cond>),
}

impl Inst {
    fn execute(&self, acc: isize) -> isize {
        match self {
            Inst::Add(a, b, None) => a.fetch(acc) + b.fetch(acc),
            Inst::Add(a, b, Some(c)) if c.check(acc) => a.fetch(acc) + b.fetch(acc),
            Inst::Sub(a, b, None) => a.fetch(acc) - b.fetch(acc),
            Inst::Sub(a, b, Some(c)) if c.check(acc) => a.fetch(acc) - b.fetch(acc),
            _ => acc,
        }
    }
}
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Puzzle {
    program: Vec<Inst>,
}

mod parser {
    use {
        super::{Arg, Cond, Inst},
        crate::parser::{parse_isize, parse_usize},
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_acc(s: &mut &str) -> ModalResult<Arg> {
        seq!(_: "acc").map(|_| Arg::Acc).parse_next(s)
    }
    fn parse_lit(s: &mut &str) -> ModalResult<Arg> {
        seq!(parse_isize).map(|(i,)| Arg::Lit(i)).parse_next(s)
    }
    fn parse_arg(s: &mut &str) -> ModalResult<Arg> {
        alt((parse_acc, parse_lit)).parse_next(s)
    }
    fn parse_cond_lt(s: &mut &str) -> ModalResult<Cond> {
        seq!(_:"acc < ", parse_isize)
            .map(|(n,)| Cond::Lt(n))
            .parse_next(s)
    }
    fn parse_cond_gt(s: &mut &str) -> ModalResult<Cond> {
        seq!(_:"acc > ", parse_isize)
            .map(|(n,)| Cond::Gt(n))
            .parse_next(s)
    }
    fn parse_cond(s: &mut &str) -> ModalResult<Cond> {
        alt((parse_cond_lt, parse_cond_gt)).parse_next(s)
    }
    fn parse_add(s: &mut &str) -> ModalResult<Inst> {
        seq!(_:"acc = ", parse_arg, _: " + ", parse_arg)
            .map(|(a1, a2)| Inst::Add(a1, a2, None))
            .parse_next(s)
    }
    fn parse_add_cond(s: &mut &str) -> ModalResult<Inst> {
        seq!(_:"acc = ", parse_arg, _: " + ", parse_arg, _: " if ", parse_cond)
            .map(|(a1, a2, cond)| Inst::Add(a1, a2, Some(cond)))
            .parse_next(s)
    }
    fn parse_sub(s: &mut &str) -> ModalResult<Inst> {
        seq!(_:"acc = ", parse_arg, _: " - ", parse_arg)
            .map(|(a1, a2)| Inst::Sub(a1, a2, None))
            .parse_next(s)
    }
    fn parse_sub_cond(s: &mut &str) -> ModalResult<Inst> {
        seq!(_:"acc = ", parse_arg, _: " - ", parse_arg, _: " if ", parse_cond)
            .map(|(a1, a2, cond)| Inst::Sub(a1, a2, Some(cond)))
            .parse_next(s)
    }
    fn parse_line(s: &mut &str) -> ModalResult<Inst> {
        alt((parse_add_cond, parse_add, parse_sub_cond, parse_sub)).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Inst>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

impl Puzzle {
    fn eval(&self, init: isize) -> isize {
        self.program.iter().fold(init, |acc, i| i.execute(acc))
    }
    fn input_bands(&self) -> Vec<(isize, isize)> {
        // TODO:
        // 1. pick up the first number occurred in conditiom part
        // 2. add offset to remaining numbers based on the first number
        // 3. based on condition, divide an input range to two ranges
    }
}

#[aoc(2026, 11)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.program = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        self.eval(2026) as usize
    }
    fn part2(&mut self) -> Self::Output2 {
        let mut lit_set: HashSet<isize> = HashSet::new();
        // for i in self.program.iter() {
        //     let a1: &Arg;
        //     let a2: &Arg;
        //     let cond: &Option<Cond>;
        //     match i {
        //         Inst::Add(a, b, c) => {
        //             a1 = a;
        //             a2 = b;
        //             cond = c;
        //         }
        //         Inst::Sub(a, b, c) => {
        //             a1 = a;
        //             a2 = b;
        //             cond = c;
        //         }
        //     }
        //     if let Arg::Lit(n) = a1 {
        //         lit_set.insert(*n);
        //     }
        //     if let Arg::Lit(n) = a2 {
        //         lit_set.insert(*n);
        //     }
        //     if let Some(c) = cond {
        //         match c {
        //             Cond::Lt(n) => lit_set.insert(*n),
        //             Cond::Gt(n) => lit_set.insert(*n),
        //         };
        //     }
        // }
        let mut lits = lit_set.iter().copied().collect::<Vec<_>>();
        lits.sort();
        let s = lits.iter().min().unwrap();
        let e = lits.iter().max().unwrap();
        dbg!(lits.len());
        dbg!(s, e);
        let mut count: usize = 0;
        for (band, range) in lits.windows(2).enumerate() {
            let b = self.eval(range[0]);
            let e = self.eval(range[1]);
            if (b >= 2026 && e <= 2026) || (b <= 2026 && e >= 2026) {
                for n in range[0]..range[1] {
                    if self.eval(n) == 2026 {
                        // println!("{band}{:?}, {n}", range);
                        count += 1;
                    }
                }
            }
            dbg!(band);
        }
        count
    }
}
