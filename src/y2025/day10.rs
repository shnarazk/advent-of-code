//! <https://adventofcode.com/2025/day/10>
#[cfg(feature = "use_lp_solver")]
use microlp::{ComparisonOp, OptimizationDirection, Problem, Variable};
#[cfg(not(feature = "use_lp_solver"))]
use std::cmp::Ordering;
use {
    crate::framework::{AdventOfCode, ParseError, aoc},
    rayon::prelude::*,
    std::collections::HashSet,
};

type Spec = (Vec<bool>, Vec<Vec<usize>>, Vec<usize>);

#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Puzzle {
    line: Vec<Spec>,
}

mod parser {
    use {
        super::Spec,
        crate::parser::parse_usize,
        winnow::{
            ModalResult, Parser,
            ascii::newline,
            combinator::{repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_indicator(s: &mut &str) -> ModalResult<Vec<bool>> {
        seq!(_: "[", repeat(1.., one_of(['#', '.']).map(|s: char| s == '#')), _: "]")
            .map(|(v,)| v)
            .parse_next(s)
    }
    fn parse_nums(s: &mut &str) -> ModalResult<Vec<usize>> {
        separated(1.., parse_usize, ",").parse_next(s)
    }
    fn parse_buttons(s: &mut &str) -> ModalResult<Vec<Vec<usize>>> {
        separated(1.., seq!(_: "(", parse_nums, _:")").map(|(v,)| v), " ").parse_next(s)
    }
    fn parse_requirement(s: &mut &str) -> ModalResult<Vec<usize>> {
        seq!(_: "{", parse_nums, _:"}").map(|(v,)| v).parse_next(s)
    }
    fn parse_line(s: &mut &str) -> ModalResult<Spec> {
        seq!(
            parse_indicator, _: " ",
            parse_buttons, _: " ",
            parse_requirement,
        )
        .parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<Spec>> {
        separated(1.., parse_line, newline).parse_next(s)
    }
}

#[aoc(2025, 10)]
impl AdventOfCode for Puzzle {
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.line = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        self.line
            .par_iter()
            .map(|(goal, buttons, _)| {
                let mut checked: HashSet<Vec<bool>> = HashSet::new();
                let mut to_visit: HashSet<Vec<bool>> = HashSet::new();
                let mut next: HashSet<Vec<bool>> = HashSet::new();
                to_visit.insert(vec![false; goal.len()]);
                for i in 1_usize.. {
                    next.clear();
                    for s in to_visit.iter() {
                        if checked.contains(s) {
                            continue;
                        }
                        checked.insert(s.clone());
                        for button in buttons.iter() {
                            let mut s1 = s.clone();
                            for bi in button.iter() {
                                s1[*bi] = !s1[*bi];
                            }
                            if s1 == *goal {
                                return i;
                            }
                            if !checked.contains(&s1) {
                                next.insert(s1);
                            }
                        }
                    }
                    std::mem::swap(&mut next, &mut to_visit);
                }
                unreachable!()
            })
            .sum::<usize>()
    }
    fn part2(&mut self) -> Self::Output2 {
        self.line
            .par_iter()
            .enumerate()
            .map(|(_, (_, buttons, goal))| {
                #[cfg(feature = "use_lp_solver")]
                let new = solve(buttons, goal);
                #[cfg(not(feature = "use_lp_solver"))]
                let new = solve2(i, buttons, goal);
                // assert_eq!(solve(buttons, goal), new);
                new
            })
            .sum::<usize>()
    }
}

#[cfg(feature = "use_lp_solver")]
fn solve(buttons: &[Vec<usize>], goals: &[usize]) -> usize {
    let mut problem = Problem::new(OptimizationDirection::Minimize);
    let mut variables: Vec<Variable> = Vec::new();
    for _ in 0..buttons.len() {
        let b = problem.add_integer_var(1.0, (0.0, f64::MAX));
        variables.push(b);
    }
    for (gi, g) in goals.iter().enumerate() {
        let mut group: Vec<(Variable, f64)> = Vec::new();
        for (bi, b) in buttons.iter().enumerate() {
            if b.contains(&gi) {
                group.push((variables[bi], 1.0));
            }
        }
        problem.add_constraint(&group, ComparisonOp::Eq, *g as f64);
    }

    let Ok(solution) = problem.solve().unwrap().into_solution() else {
        panic!();
    };
    variables
        .iter()
        .map(|b| solution[*b])
        .map(|f| f.round() as usize)
        .sum::<usize>()
}

#[cfg(not(feature = "use_lp_solver"))]
fn upper_limits(buttons: &[Vec<usize>], goal: &[usize]) -> Vec<usize> {
    buttons
        .iter()
        .map(|targets| targets.iter().map(|i| goal[*i]).min().unwrap_or_default() + 1)
        .collect::<Vec<usize>>()
}

#[cfg(not(feature = "use_lp_solver"))]
fn lower_limits(buttons: &[Vec<usize>], goal: &[usize]) -> Vec<usize> {
    let mut affectors = vec![Vec::new(); goal.len()];
    for (button_id, targets) in buttons.iter().enumerate() {
        for light_id in targets {
            affectors[*light_id].push(button_id);
        }
    }
    let mut result = vec![0; buttons.len()];
    for (light_id, bs) in affectors.iter().enumerate() {
        if bs.len() == 1 {
            result[bs[0]] = goal[light_id];
        }
    }
    result
}

#[cfg(not(feature = "use_lp_solver"))]
fn final_affectors(buttons: &[Vec<usize>], order: &[usize], num_lights: usize) -> Vec<Vec<usize>> {
    let mut last_affector: Vec<usize> = vec![0; num_lights];
    for button_id in order.iter() {
        for light_id in buttons[*button_id].iter() {
            last_affector[*light_id] = *button_id;
        }
    }
    // println!("last_affector: {:?}", &last_affector);
    (0..buttons.len())
        .map(|button_id| {
            last_affector
                .iter()
                .enumerate()
                .filter(|(_, b)| **b == button_id)
                .map(|(i, _)| i)
                .collect::<Vec<usize>>()
        })
        .collect::<Vec<Vec<usize>>>()
}

/// TODO: add documentation
#[cfg(not(feature = "use_lp_solver"))]
fn make_distance_envelops(goal: &[usize], buttons: &[Vec<usize>]) -> Vec<Vec<bool>> {
    let mut matrix: Vec<Vec<bool>> = vec![vec![false; goal.len()]; goal.len()];
    for (l_id, _) in goal.iter().enumerate() {
        for vec in buttons.iter() {
            if vec.contains(&l_id) {
                for l in vec.iter() {
                    matrix[l_id][*l] = true;
                }
            }
        }
    }
    matrix
}

#[cfg(not(feature = "use_lp_solver"))]
fn compare(flips: &[u16], goal: &[u16]) -> Ordering {
    let mut ord = Ordering::Equal;
    for (f, g) in flips.iter().zip(goal.iter()) {
        match f.cmp(g) {
            Ordering::Greater => return Ordering::Greater,
            o => {
                ord = ord.min(o);
            }
        }
    }
    ord
}

#[cfg(not(feature = "use_lp_solver"))]
struct Setting {
    _id: usize,
    order_to_index: Vec<usize>,
    final_affector: Vec<Vec<usize>>,
    available_bands: Vec<(usize, usize)>,
    distance_envelove: Vec<Vec<bool>>,
    buttons: Vec<Vec<usize>>,
    goal: Vec<u16>,
}

/// Lower bound on the number of further button presses needed to reach `goal` from `state`.
///
/// Each press raises a light by at most one, so the largest remaining deficit is admissible for A*-style pruning.
#[cfg(not(feature = "use_lp_solver"))]
fn remaining_lower_bound(
    limit: usize,
    light_state: &mut [u16],
    goal: &[u16],
    distance_envelove: &[Vec<bool>],
) -> bool {
    let mut count: usize = 0;
    loop {
        let mut max_v = 0;
        let mut max_i: usize = 0;
        for (i, (g, s)) in goal.iter().zip(light_state.iter()).enumerate() {
            let d = g.saturating_sub(*s);
            if d > max_v {
                max_v = d;
                max_i = i;
                if d as usize >= limit {
                    return false;
                }
            }
        }
        if max_v == 0 {
            break;
        }
        count += max_v as usize;
        if count >= limit {
            return false;
        }
        for (i, b) in distance_envelove[max_i].iter().enumerate() {
            if *b {
                light_state[i] = goal[i];
            }
        }
    }
    count < limit
}

#[cfg(not(feature = "use_lp_solver"))]
/// Reusable buffers for `solve2_rec`, allocated once per puzzle line.
struct Scratch {
    /// toggle count per button; entries of levels not on the current path are 0
    toggles: Vec<usize>,
    /// light flip counts per recursion level
    flips: Vec<Vec<u16>>,
    /// working copy of the flips passed to `remaining_lower_bound`
    bound: Vec<u16>,
}

#[cfg(not(feature = "use_lp_solver"))]
/// level-1まで確定した部分解に対して one step展開する。
fn solve2_rec(level: usize, best: &mut usize, setting: &Setting, scratch: &mut Scratch) {
    let Setting {
        _id: _,
        order_to_index,
        final_affector,
        available_bands,
        distance_envelove,
        buttons,
        goal,
    } = setting;
    if level == setting.buttons.len() {
        return;
    }
    let index = order_to_index[level];
    // Take this level's buffer so the recursive calls can borrow `scratch` mutably.
    let mut light_flips = std::mem::take(&mut scratch.flips[level]);
    light_flips.fill(0);
    for i in order_to_index.iter().take(level) {
        for light_id in buttons[*i].iter() {
            debug_assert!(light_flips[*light_id] as usize + scratch.toggles[*i] < 1024);
            light_flips[*light_id] += scratch.toggles[*i] as u16;
        }
    }
    for light_id in buttons[index].iter() {
        debug_assert!(light_flips[*light_id] as usize + available_bands[index].1 < 1024);
        light_flips[*light_id] += available_bands[index].1 as u16;
    }
    'next_value: for num_toggles in (available_bands[index].0..available_bands[index].1).rev() {
        scratch.toggles[index] = num_toggles;
        for light_id in buttons[index].iter() {
            debug_assert!(light_flips[*light_id] > 0);
            light_flips[*light_id] -= 1;
        }
        for light_id in final_affector[index].iter() {
            match light_flips[*light_id].cmp(&goal[*light_id]) {
                Ordering::Less => break 'next_value,
                Ordering::Equal => (),
                Ordering::Greater => continue 'next_value,
            }
        }
        let ans = scratch.toggles.iter().sum::<usize>();
        match compare(&light_flips, goal) {
            Ordering::Equal => {
                if ans < *best {
                    *best = ans;
                    // println!("-({id:>3}) {best:>4} = ∑ {button_toggles:?}");
                }
            }
            Ordering::Greater => {}
            Ordering::Less => {
                if *best <= ans {
                    continue;
                }
                scratch.bound.copy_from_slice(&light_flips);
                if !remaining_lower_bound(*best - ans, &mut scratch.bound, goal, distance_envelove)
                {
                    continue;
                }
                solve2_rec(level + 1, best, setting, scratch);
            }
        }
    }
    scratch.toggles[index] = 0;
    scratch.flips[level] = light_flips;
}

#[cfg(not(feature = "use_lp_solver"))]
fn button_order(a: &(f64, usize), b: &(f64, usize)) -> Ordering {
    match a.0.partial_cmp(&b.0) {
        Some(Ordering::Equal) => a.1.cmp(&b.1),
        Some(o) => o,
        None => unreachable!(),
    }
}

///
/// - buttons: button -> [lights]
/// - affectors_base: light -> [button]
///
#[cfg(not(feature = "use_lp_solver"))]
fn best_button_order2(buttons: &[Vec<usize>], affectors_base: &[Vec<usize>]) -> Vec<usize> {
    // println!("buttons: {:?}", &buttons);
    // println!("goal: {:?}", &goal);
    let num_buttons: usize = buttons.len();
    // build button_weight vector
    let mut result: Vec<usize> = Vec::new();
    let mut affectors: Vec<Vec<usize>> = affectors_base.to_vec();
    // println!("affectors: {:?}", &affectors);
    for _ in 0..num_buttons {
        let mut button_weights: Vec<f64> = vec![0.0; num_buttons];
        for (b_id, affcting_lights) in buttons.iter().enumerate() {
            if result.contains(&b_id) {
                button_weights[b_id] = f64::MAX;
                continue;
            }
            let mut occr = f64::MAX;
            for l_id in affcting_lights.iter() {
                if affectors[*l_id].contains(&b_id) {
                    let value = affectors[*l_id].len() as f64;
                    if value < occr {
                        occr = value;
                    }
                }
            }
            button_weights[b_id] = occr;
        }
        // println!("button_weights: {:?}", &button_weights);
        let mut tmp = button_weights
            .iter()
            .enumerate()
            .map(|(i, w)| (*w, i))
            .collect::<Vec<_>>();
        tmp.sort_by(button_order);
        // println!("sorted weights: {:?}", &tmp);
        let target: usize = tmp[0].1;
        result.push(target);
        affectors
            .iter_mut()
            .for_each(|buttons| buttons.retain(|b| *b != target));
        // println!("affectors: {:?}", &affectors);
    }
    result
}

#[cfg(not(feature = "use_lp_solver"))]
fn solve2(id: usize, buttons: &[Vec<usize>], goal: &[usize]) -> usize {
    let num_buttons: usize = buttons.len();
    let num_lights: usize = goal.len();
    debug_assert!(goal.iter().all(|n| *n <= 1024));
    let goal_u16 = goal.iter().map(|n| *n as u16).collect::<Vec<u16>>();
    // light -> [button]
    let affectors: Vec<Vec<usize>> = {
        let mut tmp: Vec<Vec<usize>> = vec![Vec::new(); num_lights];
        for (b_id, lights) in buttons.iter().enumerate() {
            for l_id in lights.iter() {
                tmp[*l_id].push(b_id);
            }
        }
        tmp
    };
    let available_bands: Vec<(usize, usize)> = lower_limits(buttons, goal)
        .iter()
        .zip(upper_limits(buttons, goal).iter())
        .map(|(l, u)| (*l, *u))
        .collect::<Vec<_>>();
    let order_to_index = best_button_order2(buttons, &affectors);
    let final_affector = final_affectors(buttons, &order_to_index, num_lights);
    let mut best = usize::MAX;
    let setting = Setting {
        _id: id,
        order_to_index,
        final_affector,
        available_bands,
        distance_envelove: make_distance_envelops(goal, buttons),
        buttons: buttons.to_vec(),
        goal: goal_u16.to_vec(),
    };
    let mut scratch = Scratch {
        toggles: vec![0; num_buttons],
        flips: vec![vec![0; num_lights]; num_buttons],
        bound: vec![0; num_lights],
    };
    solve2_rec(0, &mut best, &setting, &mut scratch);
    best
}
