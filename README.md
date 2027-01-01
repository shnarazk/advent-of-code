# Advent of Code

> Advent of Code is an Advent calendar of small programming puzzles for a variety of skill sets and skill levels that can be solved in any programming language you like. People use them as a speed contest, interview prep, company training, university coursework, practice problems, or to challenge each other.

* [adventofcode.com](https://adventofcode.com/)
* [r/adventofcode](https://www.reddit.com/r/adventofcode/)
* [unofficial survey](https://jeroenheijmans.github.io/advent-of-code-surveys/)

I solve all the problems in Rust and sometimes use some other interesting languages.

### Benchmarks

```
$ cargo run --release -- -y YEAR -b
$ lake exe aoc -y YEAR -b
$ cd misc
$ typst compile --input year=202X --format svg hist-lean4.typ hist-202X-lean4.svg
```

## 2026

![](https://github.com/user-attachments/assets/bf636b81-8a5c-4446-8482-c9cacb0e3bb9)

* [calendar](https://adventofcode.com/2026)
* [execution times](https://github.com/shnarazk/advent-of-code/blob/main/src/y2026/README.md)

- day07: we need linear programming. And I have to consider it's a float domain problem for rounding errors.
- day08: fold back reversely
- day09: exchanging or evolving xxxx
- day10: tiny changes in implementation make big differences: my first heuristics was not good
- day11: `preimage`: build the inverse function

![](misc/hist-2026-lean4.svg)

## 2025

![](https://github.com/user-attachments/assets/d9a87d41-bef7-4706-9568-6cc883dfd962)

* [calendar](https://adventofcode.com/2025)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2025/README.md)

- day04: a graph is the best for propagating changes instead of 2D matrix
- day09: problem contains only 1K points per axis like [Y2021Day22](https://adventofcode.com/2021/day/22)
- day10: ILP that I've never used

![](misc/hist-2025-lean4.svg)

## 2024 completed

![](https://github.com/user-attachments/assets/7a38eead-1109-43a9-89b5-385af0ad757d)

* [calendar](https://adventofcode.com/2024)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2024/README.md)

- day14: define meaningful images mathematically
- day17: this is a search problem that we can solve by Dijkstra nicely
- day18: bisect
- day24: a variant of search problem with a shallow but vast search space requiring mathematical intuition or analysis

![](misc/hist-2024-lean4.svg)

## 2023 completed

![](https://github.com/shnarazk/advent-of-code/assets/997855/c3a5f888-5785-49a5-b528-35cb9c2328c8.png)

* [calendar](https://adventofcode.com/2023)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2023/README.md)

![](misc/hist-2023-rust.svg)

## 2022 completed

![](https://user-images.githubusercontent.com/997855/209458247-0b73a6db-bacb-45bb-85c2-c853be5c4939.png)

* [calendar](https://adventofcode.com/2022)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2022/README.md)

![](misc/hist-2022-rust.svg)

## 2021 completed

![](https://user-images.githubusercontent.com/997855/147392328-7c1c22a5-5490-4c80-83c8-ad0c0b1474cc.png)

* [calendar](https://adventofcode.com/2021)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2021/README.md)

- day22: convert to a problem-size small world by heterogeneous scaling!

![](misc/hist-2021-rust.svg)

## 2020 completed

![](https://user-images.githubusercontent.com/997855/103133983-1f3baf80-46f1-11eb-9f72-f6a002a30701.png)

* [calendar](https://adventofcode.com/2020)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2020/README.md)

![](misc/hist-2020-rust.svg)

## 2019 completed

![](https://user-images.githubusercontent.com/997855/182404533-3f2328ec-a9ad-4b64-8103-3588eb08ea42.png)

* [calendar](https://adventofcode.com/2019)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2019/README.md)

![](misc/hist-2019-rust.svg)

## 2018 completed

![](https://user-images.githubusercontent.com/997855/188858246-f71849de-ea4c-46eb-bb05-c209738f8628.png)

* [calendar](https://adventofcode.com/2018)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2018/README.md)

![](misc/hist-2018-rust.svg)

## 2017 completed

![](https://user-images.githubusercontent.com/997855/185718427-a07f1447-a476-465e-9d96-89688e13d7d1.png)

* [calendar](https://adventofcode.com/2017)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2017/README.md)

![](misc/hist-2017-rust.svg)

## 2016 completed

![](https://user-images.githubusercontent.com/997855/173385043-6d868c3a-c54e-4846-80b2-23e3243d9987.png)

* [calendar](https://adventofcode.com/2016)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2016/README.md)

![](misc/hist-2016-rust.svg)

## 2015 completed

![](https://user-images.githubusercontent.com/997855/147841525-2a16610d-a342-46ba-8d91-30d865aa78a5.png)

* [calendar](https://adventofcode.com/2015)
* [execution time in Rust](https://github.com/shnarazk/advent-of-code/blob/main/src/y2015/README.md)

![](misc/hist-2015-rust.svg)
