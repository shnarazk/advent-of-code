//! advent of code runner
#[cfg(feature = "y2015")]
use adventofcode::y2015;
#[cfg(feature = "y2016")]
use adventofcode::y2016;
#[cfg(feature = "y2017")]
use adventofcode::y2017;
#[cfg(feature = "y2018")]
use adventofcode::y2018;
#[cfg(feature = "y2019")]
use adventofcode::y2019;
#[cfg(feature = "y2020")]
use adventofcode::y2020;
#[cfg(feature = "y2021")]
use adventofcode::y2021;
#[cfg(feature = "y2022")]
use adventofcode::y2022;
#[cfg(feature = "y2023")]
use adventofcode::y2023;
#[cfg(feature = "y2024")]
use adventofcode::y2024;
#[cfg(feature = "y2025")]
use adventofcode::y2025;
#[cfg(feature = "y2026")]
use adventofcode::y2026;
use serde::Serialize;

use {
    adventofcode::{
        aoc_arms, color,
        framework::{AdventOfCode, ConfigAoC, DATA_DIR, DayResult, JSON_DUMP_DIR},
        kde, progress,
    },
    clap::Parser,
    std::{
        fs::{self, File},
        io::prelude::*,
        time::Instant,
    },
};

pub fn main() {
    let config = ConfigAoC::parse();
    let last_day: usize = if config.year <= 2024 { 25 } else { 12 };
    if config.download {
        let Some(day) = config.day.filter(|day| (1..=last_day).contains(day)) else {
            panic!("{}No valid day{}", color::RED, color::RESET);
        };
        match download_input(config.year, day) {
            Ok(path) => println!(
                "{}# download succeeded: {}{}",
                color::MAGENTA,
                path,
                color::RESET
            ),
            Err(e) => {
                println!("{}# download failed: {}{}", color::RED, e, color::RESET);
                std::process::exit(1);
            }
        }
    } else if config.bench {
        bench(config);
    } else if config.day.is_none_or(|day| last_day < day) {
        panic!("{}No valid day{}", color::RED, color::RESET);
    } else {
        run_solver(config);
    }
}

/// Download the puzzle input with the session cookie in `$AOC_SESSION`; return the saved path.
fn download_input(year: usize, day: usize) -> Result<String, Box<dyn std::error::Error>> {
    let session =
        std::env::var("AOC_SESSION").map_err(|_| "environment variable AOC_SESSION is not set")?;
    let url = format!("https://adventofcode.com/{year}/day/{day}/input");
    let mut response = ureq::get(&url)
        .header("Cookie", format!("session={}", session.trim()))
        .header(
            "User-Agent",
            "github.com/shnarazk/advent-of-code by shujinarazaki@protonmail.com",
        )
        .call()?;
    let body = response.body_mut().read_to_string()?;
    let dir = format!("{DATA_DIR}/{year}");
    fs::create_dir_all(&dir)?;
    let path = format!("{dir}/input-day{day:>02}.txt");
    fs::write(&path, body)?;
    Ok(path)
}

fn run_solver(mut config: ConfigAoC) {
    assert!(config.day.is_some() && 0 < config.day.unwrap() && config.day.unwrap() <= 25);
    assert!(config.part <= 3);
    if config.part == 0 {
        config.serialize = true;
    }
    let beg = Instant::now();
    let result: DayResult = match config.year {
        #[cfg(feature = "y2015")]
        2015 => aoc_arms!(2015, 25),
        #[cfg(feature = "y2016")]
        2016 => aoc_arms!(2016, 25),
        #[cfg(feature = "y2017")]
        2017 => aoc_arms!(2017, 25),
        #[cfg(feature = "y2018")]
        2018 => aoc_arms!(2018, 25),
        #[cfg(feature = "y2019")]
        2019 => aoc_arms!(2019, 25),
        #[cfg(feature = "y2020")]
        2020 => aoc_arms!(2020, 25),
        #[cfg(feature = "y2021")]
        2021 => aoc_arms!(2021, 25),
        #[cfg(feature = "y2022")]
        2022 => aoc_arms!(2022, 25),
        #[cfg(feature = "y2023")]
        2023 => aoc_arms!(2023, 25),
        #[cfg(feature = "y2024")]
        2024 => aoc_arms!(2024, 25),
        #[cfg(feature = "y2025")]
        2025 => aoc_arms!(2025, 12),
        #[cfg(feature = "y2026")]
        2026 => aoc_arms!(2026, 12),
        _ => {
            println!(
                "{}invalid year: {}{}",
                color::RED,
                config.year,
                color::RESET
            );
            return;
        }
    };
    println!("{}{}{}", color::BLUE, result.text, color::RESET);
    let end = Instant::now();
    println!(
        "{}# Total execution time: {:.1} msec.{}",
        color::RED,
        (end - beg).as_secs_f64() * 1000.0,
        color::RESET
    );
}

#[derive(Serialize)]
struct ResultData {
    year: usize,
    day: usize,
    time: f64,
}

#[derive(Serialize)]
struct StatData {
    hist: Vec<(usize, f64)>,
    kde: Vec<(f64, f64)>,
}

fn bench(config: ConfigAoC) {
    let last_day: usize = if config.year <= 2024 { 25 } else { 12 };
    let year = config.year;
    let outcomes = (1..=last_day)
        .map(|day| {
            let mut config = config.clone();
            config.day = Some(day);
            // Only part 3 runs both solvers and reports their elapsed time.
            config.part = 3;
            let result: DayResult = match config.year {
                #[cfg(feature = "y2015")]
                2015 => aoc_arms!(2015, 25),
                #[cfg(feature = "y2016")]
                2016 => aoc_arms!(2016, 25),
                #[cfg(feature = "y2017")]
                2017 => aoc_arms!(2017, 25),
                #[cfg(feature = "y2018")]
                2018 => aoc_arms!(2018, 25),
                #[cfg(feature = "y2019")]
                2019 => aoc_arms!(2019, 25),
                #[cfg(feature = "y2020")]
                2020 => aoc_arms!(2020, 25),
                #[cfg(feature = "y2021")]
                2021 => aoc_arms!(2021, 25),
                #[cfg(feature = "y2022")]
                2022 => aoc_arms!(2022, 25),
                #[cfg(feature = "y2023")]
                2023 => aoc_arms!(2023, 25),
                #[cfg(feature = "y2024")]
                2024 => aoc_arms!(2024, 25),
                #[cfg(feature = "y2025")]
                2025 => aoc_arms!(2025, 12),
                #[cfg(feature = "y2026")]
                2026 => aoc_arms!(2026, 12),
                _ => panic!("invalid year for benchmark: {}", config.year),
            };
            println!("{}{}{}", color::BLUE, result.text, color::RESET);
            result
        })
        .collect::<Vec<DayResult>>();
    let results = outcomes
        .iter()
        .enumerate()
        .map(|(i, outcome)| {
            let day = i + 1;
            let time = outcome
                .time
                .unwrap_or_else(|| panic!("day {day}: no elapsed time reported"));
            progress!(format!(
                "{}day{:2}: {:?}{}",
                color::MAGENTA,
                day,
                time,
                color::RESET,
            ));
            ResultData {
                year,
                day,
                time: time.max(0.01),
            }
        })
        .collect::<Vec<_>>();
    let dump_dir = format!(
        "{}/{}/{}",
        config.aoc_project_home(),
        JSON_DUMP_DIR,
        config.year
    );
    if !matches!(fs::exists(&dump_dir), Ok(true)) {
        fs::create_dir_all(&dump_dir).unwrap_or_else(|_| panic!("failed to create {dump_dir}"));
    }
    let data_output: String = format!("{}/execution_time_rust.json", dump_dir);
    if let Ok(json) = serde_json::to_string(&results) {
        let mut file =
            File::create(&data_output).unwrap_or_else(|_| panic!("fail to open {data_output}"));
        writeln!(file, "{json}").expect("fail to save");
        println!(
            "{}# write JSON data on {}{}",
            color::MAGENTA,
            data_output,
            color::RESET,
        );
    };
    // dump histogram and KDE
    let stat_output: String = format!("{}/stats_rust.json", dump_dir);
    let times: Vec<f64> = results.iter().map(|r| r.time.log10()).collect::<Vec<_>>();
    let hi = kde::hist(&times, -1.0, 5.0, 6);
    let mut kd = kde::kde(&times, -1.0, 5.0, 6);
    kd.iter_mut().for_each(|v| {
        if v.1 < 0.01 {
            v.1 = 0.0
        }
    });
    let stat_data: StatData = StatData { hist: hi, kde: kd };
    if let Ok(json) = serde_json::to_string(&stat_data) {
        let mut file =
            File::create(&stat_output).unwrap_or_else(|_| panic!("fail to open {stat_output}"));
        writeln!(file, "{json}").expect("fail to save");
        println!(
            "{}# write stat data on {}{}",
            color::MAGENTA,
            stat_output,
            color::RESET,
        );
    };

    println!("|   day | time(ms)|");
    println!("|------:|--------:|");
    for result in results.iter() {
        println!("|    {:<2} | {:>7.1} |", result.day, result.time);
    }
    println!(
        "| y{} | {:>7.1} |",
        config.year,
        results.iter().map(|r| r.time).sum::<f64>()
    );
}
