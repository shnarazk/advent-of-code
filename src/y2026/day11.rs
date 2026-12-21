//! <https://adventofcode.com/2026/day/11>
use crate::framework::{AdventOfCode, ParseError, aoc};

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
        crate::parser::parse_isize,
        winnow::{
            ModalResult, Parser,
            ascii::newline,
            combinator::{alt, separated, seq},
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

/// Inclusive bounds on an input value; `None` means unbounded.
type Range = (Option<isize>, Option<isize>);

fn max_lo(a: Option<isize>, b: Option<isize>) -> Option<isize> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (x, None) | (None, x) => x,
    }
}

fn min_hi(a: Option<isize>, b: Option<isize>) -> Option<isize> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (x, None) | (None, x) => x,
    }
}

/// The accumulator's value as `(coefficient, constant)` in terms of the value
/// it had before the instruction. A literal has no `v` term.
fn coeff(arg: &Arg) -> (isize, isize) {
    match arg {
        Arg::Acc => (1, 0),
        Arg::Lit(n) => (0, *n),
    }
}

/// The instruction's result as `s * v + c` in terms of the accumulator `v` before it.
/// The slope must be `1` or `-1`, which holds exactly when one operand is `acc`
/// and the other is a literal. Other forms (`acc + acc`, `5 - 3`, `acc - acc`) are
/// rejected here.
fn affine(inst: &Inst) -> (isize, isize) {
    let (a, b, is_sub) = match inst {
        Inst::Add(a, b, _) => (a, b, false),
        Inst::Sub(a, b, _) => (a, b, true),
    };
    let (sa, oa) = coeff(a);
    let (sb, ob) = coeff(b);
    let (s, c) = if is_sub {
        (sa - sb, oa - ob)
    } else {
        (sa + sb, oa + ob)
    };
    assert!(
        s == 1 || s == -1,
        "instruction {inst:?} has slope {s}; expected exactly one `acc` operand"
    );
    (s, c)
}

/// Accumulator values `v` for which the condition holds (first) and fails (second).
fn cond_ranges(cond: &Cond) -> (Range, Range) {
    match *cond {
        Cond::Lt(y) => ((None, Some(y - 1)), (Some(y), None)),
        // For integers, `acc > y` is `not (acc < y + 1)`.
        Cond::Gt(y) => ((Some(y + 1), None), (None, Some(y))),
    }
}

/// Intersection of two ranges; `None` if empty.
fn intersect((a_lo, a_hi): Range, (b_lo, b_hi): Range) -> Option<Range> {
    let lo = max_lo(a_lo, b_lo);
    let hi = min_hi(a_hi, b_hi);
    match (lo, hi) {
        (Some(l), Some(h)) if l > h => None,
        _ => Some((lo, hi)),
    }
}

/// The values `v` with `s * v + c` in `range`, for `s` equal to `1` or `-1`.
/// Since `s * s = 1`, `v = s * (y - c)` for each `y` in `range`, so the bounds
/// map directly and a negative `s` swaps them. A nonempty range stays nonempty.
fn preimage((lo, hi): Range, s: isize, c: isize) -> Range {
    assert!(s == 1 || s == -1, "preimage needs slope ±1, got {s}");
    if s == 1 {
        (lo.map(|l| l - c), hi.map(|h| h - c))
    } else {
        (hi.map(|h| c - h), lo.map(|l| c - l))
    }
}

/// Sorts ranges and merges those that overlap or touch.
fn normalize(mut pieces: Vec<Range>) -> Vec<Range> {
    pieces.sort_by_key(|r| r.0);
    let mut out: Vec<Range> = Vec::with_capacity(pieces.len());
    for (lo, hi) in pieces {
        if let Some(last) = out.last_mut() {
            let touches = match (last.1, lo) {
                (None, _) => true,
                (Some(h), Some(l)) => l <= h + 1,
                (Some(_), None) => false,
            };
            if touches {
                last.1 = match (last.1, hi) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    _ => None,
                };
                continue;
            }
        }
        out.push((lo, hi));
    }
    out
}

/// Accumulator values before `inst` that reach a value in `target` after it.
fn pull_back(inst: &Inst, cond: Option<&Cond>, target: &[Range]) -> Vec<Range> {
    let (s, c) = affine(inst);
    let (holds, fails) = match cond {
        None => ((None, None), None),
        Some(k) => {
            let (h, f) = cond_ranges(k);
            (h, Some(f))
        }
    };
    let mut pieces = Vec::new();
    for &r in target {
        // The condition holds, so the instruction runs and its result must land in `r`.
        pieces.extend(intersect(preimage(r, s, c), holds));
        // The condition fails, so the accumulator is unchanged and must already be in `r`.
        if let Some(f) = fails {
            pieces.extend(intersect(r, f));
        }
    }
    normalize(pieces)
}

impl Puzzle {
    fn eval(&self, init: isize) -> isize {
        self.program.iter().fold(init, |acc, i| i.execute(acc))
    }

    /// The inputs `x` for which the program outputs 2026, as disjoint ranges.
    /// Walks the program backwards from 2026, tracking the accumulator values that
    /// still reach 2026. The first instruction's input is the set we want.
    fn input_bands(&self) -> Vec<Range> {
        self.program
            .iter()
            .rev()
            .fold(vec![(Some(2026), Some(2026))], |target, inst| {
                let cond = match inst {
                    Inst::Add(_, _, c) | Inst::Sub(_, _, c) => c,
                };
                pull_back(inst, cond.as_ref(), &target)
            })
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
        self.input_bands()
            .into_iter()
            .map(|(lo, hi)| match (lo, hi) {
                (Some(l), Some(h)) => (h - l + 1) as usize,
                _ => panic!("unbounded input range"),
            })
            .sum()
    }
}
