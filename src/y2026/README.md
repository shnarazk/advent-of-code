# 2026 Benchmark

- Apple Silicon M3
- Rust: 1.100.1, 1.101
- Lean4: v4.37.0-rc2, v4.38.0-rc2
- Factor: 0.102
- time unit is `msec`
- `^` for using a worse algorithm
- `🤖` for using AI
- `✍️` for reimplemention by hand based on AI assisted code

|   day |   Rust  |   Lean4 |  Factor |
|------:|--------:|--------:|--------:|
|    1  |     0.3 |     0.7 |     0.5 |
|    2  |     0.2 |     0.4 |     0.2 |
|    3  |    49.6 |    71.6 | ^3384.7 |
|    4  |     2.6 | [🗒️](https://github.com/shnarazk/advent-of-code/pull/165) 4.4 |  ^973.1 |
|    5  |     2.0 |     5.8 |         |
|    6  |     5.6 |    40.0 |         |
|    7  |    51.2 |  2964.4 |         |
|    8  |    78.1 |   305.3 |         |
|    9  |🤖 706.8 | 57998.4 |         |
|    10 | 🤖 55.1 | ✍️ 359.0 |        |
|    11 |  🤖 6.3 | ✍️ 69162.4 |      |
|    12 | 🤖 17.8 | ✍️ 97.6 |         |
| total |   975.7 | 131010.0|         |

![](../../misc/hist-2026-rust.svg)

![](../../misc/hist-2026-lean4.svg)
