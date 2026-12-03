//! <https://adventofcode.com/2026/day/3>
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

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct Puzzle {
    grid: Vec<Vec<bool>>,
}

impl Puzzle {
    fn used_columns(&self) -> Vec<usize> {
        (0..self.grid[0].len())
            .filter(|i| self.grid.iter().any(|l| l[*i]))
            .collect::<Vec<usize>>()
    }
    fn used_rows(&self) -> Vec<usize> {
        (0..self.grid.len())
            .filter(|i| self.grid[*i].contains(&true))
            .collect::<Vec<usize>>()
    }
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

    fn parse_line(s: &mut &str) -> ModalResult<Vec<bool>> {
        repeat(1.., one_of(('.', '#') /* ".#" */))
            .map(|s: Vec<char>| s.into_iter().map(|c| c == '#').collect::<Vec<bool>>())
            .parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Vec<bool>>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc(2026, 3)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.grid = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let cols = self.used_columns();
        let rows = self.used_rows();
        let mut count: usize = 0;
        for (i, r) in rows.iter().enumerate() {
            for (j, c) in cols.iter().enumerate() {
                for rr in rows.iter().skip(i + 1) {
                    for cc in cols.iter().skip(j + 1) {
                        if rr - r == cc - c
                            && self.grid[*r][*c]
                            && self.grid[*r][*cc]
                            && self.grid[*rr][*c]
                            && self.grid[*rr][*cc]
                        {
                            count += 1;
                        }
                    }
                }
            }
        }
        count
    }
    fn part2(&mut self) -> Self::Output2 {
        let mut grid: HashSet<(isize, isize)> = HashSet::new();
        let mut found: HashSet<[(isize, isize); 4]> = HashSet::new();
        // let mut count: usize = 0;
        for (i, l) in self.grid.iter().enumerate() {
            for (j, b) in l.iter().enumerate() {
                if *b {
                    grid.insert((i as isize, j as isize));
                }
            }
        }
        for p0 in grid.iter() {
            for p1 in grid.iter() {
                if p0 == p1 {
                    continue;
                }
                let v = (p1.0 - p0.0, p1.1 - p0.1);
                if !(v.0 >= 0 && v.1 >= 0) {
                    continue;
                }
                let a = (-v.1, v.0);
                let p2 = (p0.0 + a.0, p0.1 + a.1);
                let p3 = (p1.0 + a.0, p1.1 + a.1);
                if grid.contains(&p2) && grid.contains(&p3) {
                    let mut l = [p0.clone(), p1.clone(), p2, p3];
                    l.sort();
                    found.insert(l);
                    // count += 1;
                }
            }
        }
        found.len()
        // count
    }
}
