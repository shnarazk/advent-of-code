//! <https://adventofcode.com/2026/day/12>
use {
    crate::framework::{AdventOfCode, ParseError, aoc_at},
    std::{
        cmp::Reverse,
        collections::{BinaryHeap, VecDeque},
    },
};

type MR = Vec<Vec<char>>;
type MM = Vec<Vec<bool>>;

const NORTH: usize = 0;
const EAST: usize = 1;
const SOUTH: usize = 2;
const WEST: usize = 3;

/// Distance marking an unreachable pair of ports.
const INF: usize = usize::MAX / 4;

/// Shortest distances between the middle ports of a room, indexed by `NORTH..=WEST`.
type Ports = [[usize; 4]; 4];

/// Recursive levels above the mundane tile. The fully expanded map has side `n^(LEVELS + 1)`,
/// which is the map after the 8 expansions the puzzle asks for.
const LEVELS: usize = 9;

/// Local cell (`x`, `y`) of the middle port on `side` of an `n`×`n` room.
fn port_cell(n: usize, side: usize) -> (usize, usize) {
    let m = n / 2;
    match side {
        NORTH => (m, 0),
        EAST => (n - 1, m),
        SOUTH => (m, n - 1),
        _ => (0, m),
    }
}

/// Port distances of a mundane room, found by BFS inside the room.
fn mundane_ports(shape: &MM) -> Ports {
    let n = shape.len();
    let mut ports = [[INF; 4]; 4];
    for (a, ps) in ports.iter_mut().enumerate().take(4) {
        let (sx, sy) = port_cell(n, a);
        assert!(!shape[sy][sx], "middle port on side {a} is a wall");
        let grid = bfs(shape, (sx, sy));
        for (b, p) in ps.iter_mut().enumerate().take(4) {
            let (x, y) = port_cell(n, b);
            *p = grid[y][x];
        }
    }
    ports
}

/// Breadth-first distances inside an `n`×`n` room from `src`; walls and unreachable cells are `INF`.
fn bfs(shape: &MM, src: (usize, usize)) -> Vec<Vec<usize>> {
    let n = shape.len();
    let mut grid = vec![vec![INF; n]; n];
    grid[src.1][src.0] = 0;
    let mut queue = VecDeque::from([src]);
    while let Some((x, y)) = queue.pop_front() {
        for (nx, ny) in [
            (x + 1, y),
            (x.wrapping_sub(1), y),
            (x, y + 1),
            (x, y.wrapping_sub(1)),
        ] {
            if nx < n && ny < n && !shape[ny][nx] && grid[ny][nx] == INF {
                grid[ny][nx] = grid[y][x] + 1;
                queue.push_back((nx, ny));
            }
        }
    }
    grid
}

/// Port distances of a room built from an `n`×`n` grid of child rooms `names`, where `children`
/// holds the port distances of each child room indexed by its ASCII name.
///
/// The search runs over the middle ports of all children: each child contributes its own port
/// distances, and adjacent children are joined by one step between facing middle ports.
fn expand(names: &MR, children: &[Ports]) -> Ports {
    let n = names.len();
    let node = |r: usize, c: usize, side: usize| (r * n + c) * 4 + side;
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n * n * 4];
    for r in 0..n {
        for c in 0..n {
            let ports = &children[names[r][c] as usize];
            for (a, ps) in ports.iter().enumerate().take(4) {
                for (b, p) in ps.iter().enumerate().take(4) {
                    if a != b && *p < INF {
                        adj[node(r, c, a)].push((node(r, c, b), *p));
                    }
                }
            }
            if c + 1 < n {
                adj[node(r, c, EAST)].push((node(r, c + 1, WEST), 1));
                adj[node(r, c + 1, WEST)].push((node(r, c, EAST), 1));
            }
            if r + 1 < n {
                adj[node(r, c, SOUTH)].push((node(r + 1, c, NORTH), 1));
                adj[node(r + 1, c, NORTH)].push((node(r, c, SOUTH), 1));
            }
        }
    }
    let outer = |side: usize| {
        let (x, y) = port_cell(n, side);
        node(y, x, side)
    };
    let mut out = [[INF; 4]; 4];
    for (a, os) in out.iter_mut().enumerate() {
        let dist = dijkstra(&adj, outer(a));
        for (b, o) in os.iter_mut().enumerate() {
            *o = dist[outer(b)];
        }
    }
    out
}

fn dijkstra(adj: &[Vec<(usize, usize)>], src: usize) -> Vec<usize> {
    let mut dist = vec![INF; adj.len()];
    dist[src] = 0;
    let mut heap = BinaryHeap::from([Reverse((0usize, src))]);
    while let Some(Reverse((d, u))) = heap.pop() {
        if d > dist[u] {
            continue;
        }
        for &(v, w) in &adj[u] {
            if d + w < dist[v] {
                dist[v] = d + w;
                heap.push(Reverse((d + w, v)));
            }
        }
    }
    dist
}

#[derive(Clone, Debug, Default)]
pub struct Puzzle {
    line: Vec<(char, MR, MM)>,
}

mod parser {
    use {
        super::{MM, MR},
        winnow::{
            ModalResult, Parser,
            ascii::{alphanumeric1, newline},
            combinator::{repeat, separated, seq},
            token::one_of,
        },
    };

    fn parse_room_name(s: &mut &str) -> ModalResult<char> {
        seq!(_:"Room \"", alphanumeric1, _:"\":")
            .map(|(s,): (&str,)| s.chars().next().unwrap())
            .parse_next(s)
    }
    fn parse_room_recursive_mode(s: &mut &str) -> ModalResult<MR> {
        separated(1.., alphanumeric1, newline)
            .map(|v: Vec<&str>| v.iter().map(|s| s.chars().collect::<Vec<char>>()).collect())
            .parse_next(s)
    }
    fn parse_room_mundane_mode(s: &mut &str) -> ModalResult<MM> {
        separated(
            1..,
            repeat(1.., one_of(('.', '#')))
                .map(|v: Vec<char>| v.iter().map(|c| *c == '#').collect::<Vec<bool>>()),
            newline,
        )
        .parse_next(s)
    }
    fn parse_room(s: &mut &str) -> ModalResult<(char, MR, MM)> {
        seq!(
            parse_room_name, _: "\n\n",
            parse_room_recursive_mode, _:"\n\n",
            parse_room_mundane_mode
        )
        .parse_next(s)
    }
    pub fn parse(s: &mut &str) -> ModalResult<Vec<(char, MR, MM)>> {
        separated(1.., parse_room, "\n\n\n").parse_next(s)
    }
}

#[aoc_at(2026, 12)]
impl AdventOfCode for Puzzle {
    type Output1 = usize;
    type Output2 = String;
    fn prepare(&mut self, mut input: &str) -> Result<(), ParseError> {
        self.line = parser::parse(&mut input)?;
        Ok(())
    }
    fn part1(&mut self) -> Self::Output1 {
        // Start with the mundane tiles, then expand every room one level at a time.
        let mut ports = vec![[[INF; 4]; 4]; 128];
        for (name, _, mundane) in &self.line {
            ports[*name as usize] = mundane_ports(mundane);
        }
        for _ in 0..LEVELS {
            let mut next = vec![[[INF; 4]; 4]; 128];
            for (name, recursive, _) in &self.line {
                next[*name as usize] = expand(recursive, &ports);
            }
            ports = next;
        }
        // The map's west middle cell to its east middle cell, through the start room `T`.
        let d = ports[b'T' as usize][WEST][EAST];
        assert!(d < INF, "no path from the west to the east side of the map");
        d
    }
    fn part2(&mut self) -> Self::Output2 {
        "Completed 2026!".to_string()
    }
}
