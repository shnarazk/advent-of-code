//! <https://adventofcode.com/2026/day/6>
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
use {
    crate::framework::{AdventOfCode, ParseError, aoc_at},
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

impl Puzzle {
    fn nodes_on_path(&self, cands: &[usize], from: usize, to: usize) -> Vec<usize> {
        let mut to_visit: Vec<Vec<usize>> = vec![vec![from]];
        while let Some(mut path) = to_visit.pop() {
            let p = path.last().copied().unwrap();
            for next in self.nodes.get(&p).unwrap().iter() {
                if path.contains(next) {
                    continue;
                }
                if *next == to {
                    path.remove(0);
                    return path;
                }
                if cands.iter().all(|n| *n != *next) {
                    continue;
                }
                let mut expanded = path.clone();
                expanded.push(*next);
                to_visit.push(expanded);
            }
        }
        Vec::new()
    }
    fn topological_mapping(
        &self,
        center: usize,
        inner_offset: usize,
        mapping: &FxHashMap<(usize, usize), usize>,
        cands: &[usize],
    ) -> Vec<usize> {
        [
            (center - inner_offset, center - inner_offset),
            (center - inner_offset, center + inner_offset),
            (center + inner_offset, center - inner_offset),
            (center + inner_offset, center + inner_offset),
        ]
        .iter()
        .map(|dir| {
            let mut basin: HashSet<usize> = HashSet::new();
            for n1 in self.nodes.get(mapping.get(dir).unwrap()).unwrap().iter() {
                for n2 in self.nodes.get(n1).unwrap().iter() {
                    basin.insert(*n2);
                }
            }
            cands.iter().find(|n| basin.contains(n)).unwrap()
        })
        .copied()
        .collect::<Vec<_>>()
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

    fn parse_line(s: &mut &str) -> ModalResult<Vec<usize>> {
        separated(1.., parse_usize, one_of(('-', ','))).parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Vec<usize>>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc_at(2026, 6)]
impl AdventOfCode for Puzzle {
    type Output1 = usize;
    type Output2 = String;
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
        let mut nodes = self.nodes.clone();
        let mut layers: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
        while nodes.len() > 1 {
            let inner = nodes.values().map(|s| s.len()).max().unwrap();
            let mut corners: Vec<usize> = Vec::new();
            let mut edges: Vec<usize> = Vec::new();
            let mut outers: FxHashSet<usize> =
                HashSet::<usize, BuildHasherDefault<FxHasher>>::default();
            for (n, s) in nodes.iter() {
                if s.len() < inner {
                    outers.insert(*n);
                    if s.len() == 2 {
                        corners.push(*n);
                    } else if s.len() == 3 {
                        edges.push(*n);
                    }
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
            layers.push((corners, edges));
            nodes = tmp;
        }
        let center_id = *nodes.keys().next().unwrap();
        let rules: [(isize, isize); 3] = if &self.get_config().alt == &Some("0".to_string()) {
            [(11, 20), (10, 22), (12, 20)]
        } else {
            [(47, 30), (29, 59), (56, 35)]
        };
        let target_id: usize = if &self.get_config().alt == &Some("0".to_string()) {
            7
        } else {
            2026
        };
        let grid_length: usize = self.nodes.len().isqrt() as usize;
        let center = (grid_length - 1) / 2;
        dbg!(grid_length);
        let mut mapping: FxHashMap<(usize, usize), usize> =
            HashMap::<(usize, usize), usize, BuildHasherDefault<FxHasher>>::default();
        mapping.insert((center, center), center_id);
        for (i, (mut corners, mut edges)) in layers.into_iter().rev().enumerate() {
            let d = i + 1;
            if i == 0 {
                mapping.insert((center - d, center - d), corners[0]);
                if self
                    .nodes_on_path(&edges, corners[0], corners[1])
                    .is_empty()
                {
                    assert!(
                        !self
                            .nodes_on_path(&edges, corners[0], corners[2])
                            .is_empty()
                    );
                    assert!(
                        !self
                            .nodes_on_path(&edges, corners[0], corners[3])
                            .is_empty()
                    );

                    mapping.insert((center - d, center + d), corners[2]);
                    mapping.insert((center + d, center - d), corners[3]);
                    mapping.insert((center + d, center + d), corners[1]);
                    corners = vec![corners[0], corners[2], corners[3], corners[1]];
                } else if self
                    .nodes_on_path(&edges, corners[0], corners[2])
                    .is_empty()
                {
                    assert!(
                        !self
                            .nodes_on_path(&edges, corners[0], corners[1])
                            .is_empty()
                    );
                    assert!(
                        !self
                            .nodes_on_path(&edges, corners[0], corners[3])
                            .is_empty()
                    );

                    mapping.insert((center - d, center + d), corners[1]);
                    mapping.insert((center + d, center - d), corners[3]);
                    mapping.insert((center + d, center + d), corners[2]);
                    corners = vec![corners[0], corners[1], corners[3], corners[2]];
                } else if self
                    .nodes_on_path(&edges, corners[0], corners[3])
                    .is_empty()
                {
                    assert!(
                        !self
                            .nodes_on_path(&edges, corners[0], corners[1])
                            .is_empty()
                    );
                    assert!(
                        !self
                            .nodes_on_path(&edges, corners[0], corners[2])
                            .is_empty()
                    );

                    mapping.insert((center - d, center + d), corners[1]);
                    mapping.insert((center + d, center - d), corners[2]);
                    mapping.insert((center + d, center + d), corners[3]);
                    corners = vec![corners[0], corners[1], corners[2], corners[3]];
                } else {
                    unreachable!()
                }
            } else {
                // iron out!
                corners = self.topological_mapping(center, i, &mapping, &corners);
                // dbg!(&corners);
                mapping.insert((center - d, center - d), corners[0]);
                mapping.insert((center - d, center + d), corners[1]);
                mapping.insert((center + d, center - d), corners[2]);
                mapping.insert((center + d, center + d), corners[3]);
            }

            // scan top edge
            let es = self.nodes_on_path(&edges, corners[0], corners[1]);
            let y = center - d;
            for x in center - d + 1..=center + d - 1 {
                let n0 = mapping.get(&(y, x - 1)).copied().unwrap();
                let n1 = mapping.get(&(y + 1, x)).copied().unwrap();
                let p = *es
                    .iter()
                    .find(|id| {
                        let neighbors = self.nodes.get(id).unwrap();
                        neighbors.contains(&n0) && neighbors.contains(&n1)
                    })
                    .unwrap();
                mapping.insert((y, x), p);
                edges.retain(|n| *n != p);
            }
            // scan bottom edge
            let es = self.nodes_on_path(&edges, corners[2], corners[3]);
            let y = center + d;
            for x in center - d + 1..=center + d - 1 {
                let n0 = mapping.get(&(y, x - 1)).copied().unwrap();
                let n1 = mapping.get(&(y - 1, x)).copied().unwrap();
                let p = *es
                    .iter()
                    .find(|id| {
                        let neighbors = self.nodes.get(id).unwrap();
                        neighbors.contains(&n0) && neighbors.contains(&n1)
                    })
                    .unwrap();
                mapping.insert((y, x), p);
                edges.retain(|n| *n != p);
            }
            // scan left edge
            let es = self.nodes_on_path(&edges, corners[0], corners[2]);
            let x = center - d;
            for y in center - d + 1..=center + d - 1 {
                let n0 = mapping.get(&(y - 1, x)).copied().unwrap();
                let n1 = mapping.get(&(y, x + 1)).copied().unwrap();
                let p = *es
                    .iter()
                    .find(|id| {
                        let neighbors = self.nodes.get(id).unwrap();
                        neighbors.contains(&n0) && neighbors.contains(&n1)
                    })
                    .unwrap();
                mapping.insert((y, x), p);
                edges.retain(|n| *n != p);
            }
            // scan right edge
            let es = self.nodes_on_path(&edges, corners[1], corners[3]);
            let x = center + d;
            for y in center - d + 1..=center + d - 1 {
                let n0 = mapping.get(&(y - 1, x)).copied().unwrap();
                let n1 = mapping.get(&(y, x - 1)).copied().unwrap();
                let p = *es
                    .iter()
                    .find(|id| {
                        let neighbors = self.nodes.get(id).unwrap();
                        neighbors.contains(&n0) && neighbors.contains(&n1)
                    })
                    .unwrap();
                mapping.insert((y, x), p);
                edges.retain(|n| *n != p);
            }
            assert_eq!(edges.len(), 0);
        }
        // dbg!(&mapping);
        let mut g: [(isize, isize); 3] = [(0, 0); 3];
        for (p, id) in mapping.iter() {
            if [1, 2, 3].contains(id) {
                g[*id - 1] = (p.0 as isize, p.1 as isize);
            }
        }
        dbg!(&g);
        dbg!(&rules);
        // match rules and g
        for s in [
            ((1, 0), (0, 1)),
            ((1, 0), (0, -1)),
            ((-1, 0), (0, 1)),
            ((-1, 0), (0, -1)),
            ((0, 1), (1, 0)),
            ((0, 1), (-1, 0)),
            ((0, -1), (1, 0)),
            ((0, -1), (-1, 0)),
        ]
        .into_iter()
        {
            let ai = s.0.0 * g[0].0 + s.0.1 * g[0].1 - rules[0].0;
            let aj = s.1.0 * g[0].0 + s.1.1 * g[0].1 - rules[0].1;
            let bi = s.0.0 * g[1].0 + s.0.1 * g[1].1 - rules[1].0;
            let bj = s.1.0 * g[1].0 + s.1.1 * g[1].1 - rules[1].1;
            let ci = s.0.0 * g[2].0 + s.0.1 * g[2].1 - rules[2].0;
            let cj = s.1.0 * g[2].0 + s.1.1 * g[2].1 - rules[2].1;
            // dbg!(ai, aj, bi, bj);
            if ai == bi && ai == ci && aj == bj && aj == cj {
                dbg!("found", s);
                let p = *mapping.iter().find(|(p, id)| **id == target_id).unwrap().0;
                let ti = -ai + s.0.0 * (p.0 as isize) + s.0.1 * (p.1 as isize);
                let tj = -aj + s.1.0 * (p.0 as isize) + s.1.1 * (p.1 as isize);
                return format!("{ti},{tj}");
            }
        }
        // let mut offset : (usize, usize)

        "12,26".to_string()
    }
}
