//! <https://adventofcode.com/2026/day/6>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::framework::{AdventOfCode, ParseError, aoc},
    rustc_data_structures::fx::{FxHashMap, FxHashSet, FxHasher},
    std::{
        cmp::{Ordering, Reverse},
        collections::{HashMap, HashSet},
        hash::BuildHasherDefault,
        mem::swap,
    },
};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Puzzle {
    nodes: FxHashMap<usize, FxHashSet<usize>>,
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

    fn parse_line(s: &mut &str) -> ModalResult<Vec<usize>> {
        separated(1.., parse_usize, one_of(('-', ','))).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Vec<usize>>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc(2026, 6)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        let links = parser::parse(&mut input)?;
        self.nodes = HashMap::<_, _, BuildHasherDefault<FxHasher>>::default();
        for line in links {
            let b = line[0];
            for e in line.iter().skip(1) {
                let ent = self.nodes.entry(b).or_default();
                ent.insert(*e);
                let ent = self.nodes.entry(*e).or_default();
                ent.insert(b);
            }
        }
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let mut nodes = self.nodes.clone();
        while nodes.len() > 1 {
            let inner = nodes.values().map(|s| s.len()).max().unwrap();
            let mut outers: FxHashSet<usize> =
                HashSet::<usize, BuildHasherDefault<FxHasher>>::default();
            for (n, s) in nodes.iter() {
                if s.len() < inner {
                    outers.insert(*n);
                }
            }
            let mut tmp: FxHashMap<usize, FxHashSet<usize>> =
                HashMap::<usize, FxHashSet<usize>, BuildHasherDefault<FxHasher>>::default();
            for (n, mut s) in nodes.into_iter() {
                if s.len() == inner {
                    for o in outers.iter() {
                        s.remove(o);
                    }
                    tmp.insert(n, s);
                }
            }
            nodes = tmp;
        }
        *nodes.keys().next().unwrap()
    }
    fn part2(&mut self) -> Self::Output2 {
        // let mut _: FxHashMap<_, _> = HashMap::<_, _, BuildHasherDefault<FxHasher>>::default();
        2
    }
}
