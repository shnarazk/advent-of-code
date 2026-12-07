//! <https://adventofcode.com/2026/day/7>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::framework::{AdventOfCode, ParseError, aoc_at},
    microlp::{ComparisonOp, OptimizationDirection, Problem, Variable},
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

impl Puzzle {
    fn nodes(&mut self) -> HashSet<String> {
        let mut nodes: HashSet<String> = HashSet::new();
        for desc in self.nodes.iter_mut() {
            match desc {
                Desc::At(s, _, _) => {
                    nodes.insert(s.clone());
                }
                Desc::From(s, _, _, t) => {
                    nodes.insert(s.clone());
                    nodes.insert(t.clone());
                }
                Desc::Between(s, t, u) => {
                    nodes.insert(s.clone());
                    nodes.insert(t.clone());
                    nodes.insert(u.clone());
                }
            }
        }
        nodes
    }
    fn substitute(&mut self, from: String, to: String) {
        assert_ne!(&from, "X");
        assert!(!self.position.contains_key(&from));
        assert!(!self.level.contains_key(&from));
        for desc in self.nodes.iter_mut() {
            match desc {
                Desc::At(s, _, _) if *s == from => {
                    unreachable!("");
                }
                Desc::From(s, _, _, _) if *s == from => {
                    *s = to.clone();
                }
                Desc::From(_, _, _, f) if *f == from => {
                    *f = to.clone();
                }
                Desc::Between(s, _, _) if *s == from => {
                    *s = to.clone();
                }
                Desc::Between(_, f1, _) if *f1 == from => {
                    *f1 = to.clone();
                }
                Desc::Between(_, _, f2) if *f2 == from => {
                    *f2 = to.clone();
                }
                _ => (),
            }
        }
    }
    fn fill(&mut self) {
        self.level = HashMap::default();
        self.position = HashMap::default();
        // dbg!(&self.nodes);
        'sub: for i in 0..80 {
            /*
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
                        Desc::From(s, x, y, f)
                            if self.level.contains_key(s) && self.level.contains_key(f) =>
                        {
                            let p = self.position.get(s).unwrap();
                            let q = self.position.get(f).unwrap();
                            assert_eq!(p.0 as isize, q.0 as isize + *x);
                            assert_eq!(p.0 as isize, q.0 as isize + *x);
                        }
                        Desc::From(s, x, y, f)
                            if !self.level.contains_key(s) && self.level.contains_key(f) =>
                        {
                            let l = self.level.get(f).unwrap();
                            let p = self.position.get(f).unwrap();
                            self.level.insert(s.clone(), *l + 1);
                            self.position.insert(
                                s.clone(),
                                ((p.0 as isize + *x) as usize, (p.1 as isize + *y) as usize),
                            );
                            propageted = true;
                        }
                        Desc::From(s, x, y, f)
                            if self.level.contains_key(s) && !self.level.contains_key(f) =>
                        {
                            let l = self.level.get(s).unwrap();
                            let p = self.position.get(s).unwrap();
                            self.level.insert(f.clone(), *l + 1);
                            self.position.insert(
                                f.clone(),
                                ((p.0 as isize - *x) as usize, (p.1 as isize - *y) as usize),
                            );
                            propageted = true;
                        }
                        Desc::From(s, x, y, f) => {
                            assert!((*x, *y) != (0, 0));
                        }
                        Desc::Between(s, f1, f2)
                            if self.level.contains_key(s)
                                && self.level.contains_key(f1)
                                && self.level.contains_key(f2) =>
                        {
                            let p0 = self.position.get(s).unwrap();
                            let p1 = self.position.get(f1).unwrap();
                            let p2 = self.position.get(f2).unwrap();
                            assert_eq!(p0.0, (p1.0 + p2.0) / 2);
                            assert_eq!(p0.1, (p1.1 + p2.1) / 2);
                        }
                        Desc::Between(s, f1, f2)
                            if !self.level.contains_key(s)
                                && self.level.contains_key(f1)
                                && self.level.contains_key(f2) =>
                        {
                            let l1 = self.level.get(f1).unwrap();
                            let l2 = self.level.get(f2).unwrap();
                            let p1 = self.position.get(f1).unwrap();
                            let p2 = self.position.get(f2).unwrap();
                            self.level.insert(s.clone(), *l1.max(l2) + 1);
                            self.position
                                .insert(s.clone(), ((p1.0 + p2.0) / 2, (p1.1 + p2.1) / 2));
                            propageted = true;
                        }
                        Desc::Between(s, f1, f2)
                            if self.level.contains_key(s)
                                && !self.level.contains_key(f1)
                                && self.level.contains_key(f2) =>
                        {
                            let l1 = self.level.get(s).unwrap();
                            let l2 = self.level.get(f2).unwrap();
                            let p1 = self.position.get(s).unwrap();
                            let p2 = self.position.get(f2).unwrap();
                            self.level.insert(f1.clone(), *l1.max(l2) + 1);
                            self.position
                                .insert(f1.clone(), (p1.0 * 2 - p2.0, p1.1 * 2 - p2.1));
                            propageted = true;
                        }
                        Desc::Between(s, f1, f2)
                            if self.level.contains_key(s)
                                && self.level.contains_key(f1)
                                && !self.level.contains_key(f2) =>
                        {
                            let l1 = self.level.get(s).unwrap();
                            let l2 = self.level.get(f1).unwrap();
                            let p1 = self.position.get(s).unwrap();
                            let p2 = self.position.get(f1).unwrap();
                            self.level.insert(f2.clone(), *l1.max(l2) + 1);
                            self.position
                                .insert(f2.clone(), (p1.0 * 2 - p2.0, p1.1 * 2 - p2.1));
                            propageted = true;
                        }
                        _ => (),
                    }
                }
            }
            */
            let nodes: HashMap<String, usize> = self
                .nodes()
                .into_iter()
                .enumerate()
                .map(|(i, n)| (n, i))
                .collect::<HashMap<String, usize>>();
            {
                let mut problem = Problem::new(OptimizationDirection::Minimize);
                let mut variables: Vec<Variable> = Vec::new();
                for _ in nodes.iter() {
                    // let b = problem.add_integer_var(1.0, (i32::MIN, i32::MAX));
                    let b = problem.add_var(1.0, (0.0, f64::INFINITY));
                    variables.push(b);
                    // let b = problem.add_integer_var(1.0, (i32::MIN, i32::MAX));
                    let b = problem.add_var(1.0, (0.0, f64::INFINITY));
                    variables.push(b);
                }
                for (n, (x, y)) in self.position.iter() {
                    let mut group_x: Vec<(Variable, f64)> = Vec::new();
                    let mut group_y: Vec<(Variable, f64)> = Vec::new();
                    let i = nodes[n];
                    group_x.push((variables[2 * i], 1.0));
                    // problem.add_constraint(&group_x, ComparisonOp::Eq, *x as f64);
                    group_y.push((variables[2 * i + 1], 1.0));
                    // problem.add_constraint(&group_y, ComparisonOp::Eq, *y as f64);
                }
                for desc in self.nodes.iter() {
                    let mut group_x: Vec<(Variable, f64)> = Vec::new();
                    let mut group_y: Vec<(Variable, f64)> = Vec::new();
                    match desc {
                        Desc::At(n, x, y) => {
                            let mut group_x: Vec<(Variable, f64)> = Vec::new();
                            let mut group_y: Vec<(Variable, f64)> = Vec::new();
                            let i = nodes[n];
                            group_x.push((variables[2 * i], 1.0));
                            problem.add_constraint(&group_x, ComparisonOp::Eq, *x as f64);
                            group_y.push((variables[2 * i + 1], 1.0));
                            problem.add_constraint(&group_y, ComparisonOp::Eq, *y as f64);
                        }
                        // Desc::From(s, x, y, f)
                        //     if self.level.contains_key(s) && self.level.contains_key(f) => {}
                        Desc::From(a, x, y, b) => {
                            let i = nodes[a];
                            let j = nodes[b];
                            group_x.push((variables[2 * i], 1.0));
                            group_x.push((variables[2 * j], -1.0));
                            problem.add_constraint(&group_x, ComparisonOp::Eq, *x as f64);
                            group_y.push((variables[2 * i + 1], 1.0));
                            group_y.push((variables[2 * j + 1], -1.0));
                            problem.add_constraint(&group_y, ComparisonOp::Eq, *y as f64);
                        }
                        // Desc::Between(a, b, c)
                        //     if self.level.contains_key(a)
                        //         && self.level.contains_key(b)
                        //         && self.level.contains_key(c) => {}
                        Desc::Between(a, b, c) => {
                            let i = nodes[a];
                            let j = nodes[b];
                            let k = nodes[c];
                            group_x.push((variables[2 * i], 2.0));
                            group_x.push((variables[2 * j], -1.0));
                            group_x.push((variables[2 * k], -1.0));
                            problem.add_constraint(&group_x, ComparisonOp::Eq, 0.0);
                            group_y.push((variables[2 * i + 1], 2.0));
                            group_y.push((variables[2 * j + 1], -1.0));
                            group_y.push((variables[2 * k + 1], -1.0));
                            problem.add_constraint(&group_y, ComparisonOp::Eq, 0.0);
                        }
                    }
                }

                let Ok(solution) = problem.solve().unwrap().into_solution() else {
                    panic!();
                };
                let solution_vec = variables
                    .iter()
                    .map(|b| solution[*b])
                    .map(|f| f.round() as usize)
                    .collect::<Vec<usize>>();
                for (n, i) in nodes.iter() {
                    self.position.insert(
                        n.to_string(),
                        (solution_vec[2 * i], solution_vec[2 * i + 1]),
                    );
                }
            }
            break 'sub;
        }
        // dbg!(self.nodes().len(), self.level.len(),);
    }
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
        self.fill();
        dbg!(self.position.len());
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        let p = self.position.get("SHOVEL").unwrap();
        format!("{},{}", p.0, p.1)
    }
    fn part2(&mut self) -> Self::Output1 {
        dbg!(self.position.get("X"));
        let p = self.position.get("X").unwrap();
        format!("{},{}", p.0, p.1)
    }
}
