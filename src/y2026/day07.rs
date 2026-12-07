//! <https://adventofcode.com/2026/day/7>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::framework::{AdventOfCode, ParseError, aoc_at},
    rustc_data_structures::fx::{FxHashMap, FxHashSet, FxHasher},
    serde::Serialize,
    std::{
        cmp::{Ordering, Reverse},
        collections::{BinaryHeap, HashMap, HashSet},
        hash::BuildHasherDefault,
        mem::swap,
    },
};

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
enum Desc {
    At(String, usize, usize),
    From(String, isize, isize, String),
    Between(String, String, String),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Puzzle {
    nodes: Vec<Desc>,
    level: HashMap<String, usize>,
    position: HashMap<String, (usize, usize)>,
}

mod parser {
    use {
        super::Desc,
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::{alpha1, newline, space1},
            combinator::{alt, repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_sentence1(s: &mut &str) -> ModalResult<Desc> {
        seq!(alpha1, _: " is at ", parse_usize, _: ",", parse_usize)
            .map(|(s, a, b)| Desc::At(s.to_string(), a, b))
            .parse_next(s)
    }
    fn parse_sentence2(s: &mut &str) -> ModalResult<Desc> {
        seq!(alpha1, _: " is ", one_of(('-', '+')), parse_usize, _: ",", one_of(('-', '+')), parse_usize, _: " from ", alpha1)
            .map(| (n1, s1, i1, s2, i2, n2) | Desc::From(n1.to_string(), if s1 == '-' { -(i1 as isize) } else { i1 as isize }, if s2 == '-' {-(i2 as isize)} else { i2 as isize}, n2.to_string()))
        .parse_next(s)
    }
    fn parse_sentence3(s: &mut &str) -> ModalResult<Desc> {
        seq!(alpha1, _: " is between ", alpha1, _: " and ", alpha1)
            .map(|(n1, n2, n3): (&str, &str, &str)| {
                Desc::Between(n1.to_string(), n2.to_string(), n3.to_string())
            })
            .parse_next(s)
    }
    fn parse_line(s: &mut &str) -> ModalResult<Desc> {
        alt((parse_sentence1, parse_sentence2, parse_sentence3)).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Desc>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc_at(2026, 7)]
impl AdventOfCode for Puzzle {
    type Output1 = String;
    type Output2 = String;
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.nodes = parser::parse(&mut input)?;
        self.level = HashMap::default();
        self.position = HashMap::default();
        // dbg!(&self.nodes);
        let mut propageted = true;
        while propageted {
            propageted = false;
            for n in self.nodes.iter() {
                match n {
                    Desc::At(s, x, y) if !self.level.contains_key(s) => {
                        self.level.insert(s.clone(), 0);
                        self.position.insert(s.clone(), (*x, *y));
                        propageted = true;
                    }
                    Desc::From(s, x, y, f) if !self.level.contains_key(s) => {
                        if let Some(l) = self.level.get(f) {
                            self.level.insert(s.clone(), *l + 1);
                            let p = self.position.get(f).unwrap();
                            self.position.insert(
                                s.clone(),
                                ((p.0 as isize + *x) as usize, (p.1 as isize + *y) as usize),
                            );
                            propageted = true;
                        }
                    }
                    Desc::Between(s, f1, f2) if !self.level.contains_key(s) => {
                        if let Some(l1) = self.level.get(f1)
                            && let Some(l2) = self.level.get(f2)
                        {
                            self.level.insert(s.clone(), *l1.max(l2) + 1);
                            let p1 = self.position.get(f1).unwrap();
                            let p2 = self.position.get(f2).unwrap();
                            self.position
                                .insert(s.clone(), ((p1.0 + p2.0) / 2, (p1.1 + p2.1) / 2));

                            propageted = true;
                        }
                    }
                    _ => (),
                }
            }
        }
        // dbg!(&self.level);
        // dbg!(&self.position);
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let p = self.position.get("SHOVEL").unwrap();
        format!("{},{}", p.0, p.1)
    }
    fn part2(&mut self) -> Self::Output1 {
        dbg!(self.position.get("X"));
        let mut mapping: HashSet<(usize, usize)> = HashSet::new();
        let mut c = 0;
        for (s, p) in &self.position {
            mapping.insert(*p);
            c += 1;
        }
        dbg!(c);
        let i0 = mapping.iter().map(|p| p.0).min().unwrap();
        let i1 = mapping.iter().map(|p| p.0).max().unwrap();
        let j0 = mapping.iter().map(|p| p.1).min().unwrap();
        let j1 = mapping.iter().map(|p| p.1).max().unwrap();
        dbg!(i0, i1, j0, j1);
        let mut g: [[bool; 80]; 80] = [[false; 80]; 80];
        let stepi = (i1 - i0) / 80 + 1;
        let stepj = (j1 - j0) / 80 + 1;
        for p0 in mapping.iter() {
            g[(p0.0 - i0) / stepi][(p0.1 - j0) / stepj] = true;
            for p1 in mapping.iter() {
                if !(p0.0 < p1.0 && p0.1 < p1.1) {
                    continue;
                }
                let p2 = (p0.0, p1.1);
                let p3 = (p1.0, p0.1);
                if mapping.contains(&p2) && mapping.contains(&p3) {
                    dbg!();
                }
            }
        }
        for i in 0..80 {
            for j in 0..80 {
                print!("{}", if g[i][j] { '#' } else { '.' });
            }
            println!();
        }
        let length = 1;
        let mut m = 0;
        for i in i0..=i1 {
            for j in j0..=j1 {
                let mut c = 0;
                let mut v: Vec<(isize, isize)> = Vec::new();
                if !mapping.contains(&(i, j)) {
                    continue;
                }
                // if mapping.contains(&(i - length, j - length))
                // && mapping.contains(&(i - length, j + length))
                // && mapping.contains(&(i - length, j - length))
                // && mapping.contains(&(i - length, j - length))
                // {
                //     dbg!();
                // }
                for di in -length..=length {
                    for dj in -length..=length {
                        let p = ((i as isize - di) as usize, (j as isize - dj) as usize);
                        if mapping.contains(&p) {
                            c += 1;
                            v.push((p.0 as isize - i as isize, p.1 as isize - j as isize));
                        }
                    }
                }
                // c += (1..length)
                //     .filter(|d| mapping.contains(&(i - d, j - d)))
                //     .count();
                // c += (1..length)
                //     .filter(|d| mapping.contains(&(i - d, j + d)))
                //     .count();
                // c += (1..length)
                //     .filter(|d| mapping.contains(&(i + d, j - d)))
                //     .count();
                // c += (1..length)
                //     .filter(|d| mapping.contains(&(i + d, j + d)))
                //     .count();
                // if c > 4 * length {
                //     dbg!();
                // }
                if c > m {
                    m = c;
                    dbg!(v);
                }
            }
        }
        dbg!(m);
        "???".to_string()
    }
}
