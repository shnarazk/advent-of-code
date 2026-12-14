//! data handling framework
pub use aoc_macro::{aoc, aoc_at};

use {
    crate::color,
    clap::Parser,
    serde::Deserialize,
    std::collections::HashMap,
    std::sync::OnceLock,
    std::{
        fmt,
        fs::File,
        io::prelude::*,
        path::{Path, PathBuf},
        time::Instant,
    },
};

pub const JSON_DUMP_DIR: &str = "misc";
pub const DATA_DIR: &str = "data";

#[derive(Clone, Debug, Default, Parser)]
#[command(author, version, about, long_about = None)]
pub struct ConfigAoC {
    /// Dump all execution times to misc/YEAR/execution_time.json
    #[arg(short, long)]
    pub bench: bool,
    /// Target year like 2023
    #[arg(short, long, default_value_t = 2026)]
    pub year: usize,
    /// Target section, 0 is used for dumping a problem as JSON
    #[arg(short, long, default_value_t = 3)]
    pub part: usize,
    /// Target day like 1
    pub day: Option<usize>,
    /// Extra data filename segment like "test1" for "input-day##-test1.txt"
    pub alt: Option<String>,
    /// activate 'dump' function for JSON serialization
    #[arg(short, long)]
    pub serialize: bool,
    /// Download the input of the target day to data/YEAR/input-dayDD.txt, using $AOC_SESSION as the session cookie
    #[arg(short, long)]
    pub download: bool,
}
impl ConfigAoC {
    /// return the project directory
    pub fn aoc_project_home(&self) -> String {
        std::env::var("AOC_DIR").expect("Env var AOC_DIR is not defined.")
    }
    /// return data file name
    fn data_filename(&self, year: usize, day: usize) -> Result<String, ParseError> {
        match &self.alt {
            Some(ext) if ext == "-" => Ok("A test input".to_string()),
            Some(ext) => Ok(format!(
                "{}/{DATA_DIR}/{year}/input-day{day:>02}-{ext}.txt",
                self.aoc_project_home()
            )),
            None => Ok(format!(
                "{}/{DATA_DIR}/{year}/input-day{day:>02}.txt",
                self.aoc_project_home()
            )),
        }
    }
    /// return the file name for serialization
    fn serialization_filename(&self, year: usize, day: usize) -> Result<String, ParseError> {
        match &self.alt {
            Some(ext) if ext == "-" => Ok("test.json".to_string()),
            Some(ext) => Ok(format!(
                "{}/{JSON_DUMP_DIR}/{year}/day{day:>02}-{ext}.json",
                self.aoc_project_home()
            )),
            None => Ok(format!(
                "{}/{JSON_DUMP_DIR}/{year}/day{day:>02}.json",
                self.aoc_project_home()
            )),
        }
    }
    pub fn serialization_path(
        &self,
        year: usize,
        day: usize,
        key: &str,
    ) -> Result<PathBuf, ParseError> {
        match &self.alt {
            Some(ext) if ext == "-" => Ok(PathBuf::from("test.json")),
            Some(ext) => Ok(PathBuf::from(format!(
                "{}/{JSON_DUMP_DIR}/{year}/day{day:>02}-{ext}-{key}",
                self.aoc_project_home()
            ))),
            None => Ok(PathBuf::from(format!(
                "{}/{JSON_DUMP_DIR}/{year}/day{day:>02}-{key}",
                self.aoc_project_home()
            ))),
        }
    }
}

static CONFIG: OnceLock<ConfigAoC> = OnceLock::new();

/// IT MUST BE UNDER THE HOOD
#[derive(Debug)]
pub enum Answer<Output1: Sized + fmt::Debug + PartialEq, Output2: Sized + fmt::Debug + PartialEq> {
    Answers((Output1, String), (Output2, String), f64),
    Part1(Output1, String),
    Part2(Output2, String),
    Dump,
    None,
}

impl<O1, O2> fmt::Display for Answer<O1, O2>
where
    O1: fmt::Debug + Eq,
    O2: fmt::Debug + Eq,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Answer::Answers((o1, c1), (o2, c2), t) => {
                let m1 = {
                    if c1.is_empty() {
                        ""
                    } else if c1 == &format!("{o1:?}") {
                        " ✅"
                    } else {
                        " ❌"
                    }
                };
                let m2 = {
                    if c2.is_empty() {
                        ""
                    } else if c2 == &format!("{o2:?}") {
                        " ✅"
                    } else {
                        " ❌"
                    }
                };
                write!(f, "Answers: {o1:?}{m1}, {o2:?}{m2} ({t:.1} msec.)")
            }
            Answer::Part1(o, c) => {
                let m = {
                    if c.is_empty() {
                        ""
                    } else if c == &format!("{o:?}") {
                        " ✅"
                    } else {
                        " ❌"
                    }
                };
                write!(f, "Part1: {o:?}{m}")
            }
            Answer::Part2(o, c) => {
                let m = {
                    if c.is_empty() {
                        ""
                    } else if c == &format!("{o:?}") {
                        " ✅"
                    } else {
                        " ❌"
                    }
                };
                write!(f, "Part2: {o:?}{m}")
            }
            Answer::Dump => write!(f, ""),
            Answer::None => write!(f, "No answer"),
        }
    }
}

/// The outcome of one day's solver with its output types erased, so that every year's `aoc_arms!` arm has the same type.
pub struct DayResult {
    /// Elapsed milliseconds of both parts; present only when part 3 was run.
    pub time: Option<f64>,
    /// The answer as `Answer` displays it.
    pub text: String,
}

impl<O1, O2> From<Answer<O1, O2>> for DayResult
where
    O1: fmt::Debug + Eq,
    O2: fmt::Debug + Eq,
{
    fn from(answer: Answer<O1, O2>) -> Self {
        let text = answer.to_string();
        let time = match answer {
            Answer::Answers(_, _, t) => Some(t),
            _ => None,
        };
        DayResult { time, text }
    }
}

/// A custom error type for errors during reading data file
#[derive(Debug, Eq, PartialEq)]
pub struct ParseError;

impl std::convert::From<std::num::ParseIntError> for ParseError {
    fn from(_: std::num::ParseIntError) -> Self {
        ParseError
    }
}

impl<T> std::convert::From<winnow::error::ErrMode<T>> for ParseError {
    fn from(_: winnow::error::ErrMode<T>) -> Self {
        ParseError
    }
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "End of Stream")
    }
}

impl std::error::Error for ParseError {}

/// The standard interface for a problem description with solving methods
pub trait AdventOfCode: fmt::Debug + Clone + Default {
    type Output1: fmt::Debug + PartialEq;
    type Output2: fmt::Debug + PartialEq;
    const YEAR: usize;
    const DAY: usize;
    /// Parse all from the contents an input file then some post-processing.
    /// ## A typical implementation example
    /// ```ignore
    /// fn prepare(&mut self, input: &str) -> Result<(), ParseError> {
    ///     self.line = parser::parse(&mut input);
    ///     Ok(())
    /// }
    /// ```
    fn prepare(&mut self, mut _input: &str) -> Result<(), ParseError> {
        Ok(())
    }
    /// # UNDER THE HOOD
    fn load_data(config: ConfigAoC) -> Result<String, ParseError> {
        fn load_file(file_name: String) -> Result<String, ParseError> {
            match File::open(&file_name) {
                Ok(mut file) => {
                    let mut contents = String::new();
                    if let Err(e) = file.read_to_string(&mut contents) {
                        panic!("Can't read {file_name}: {e:?}");
                    }
                    // println!("# loaded {}", &file_name);
                    Ok(contents)
                }
                Err(e) => panic!("Can't read {file_name}: {e:?}"),
            }
        }
        load_file(config.data_filename(Self::YEAR, Self::DAY)?)
    }
    /// # UNDER THE HOOD
    /// Return the verified answers from the answer file.
    /// "" will be used as default value (no file, no field, or not-stored explicitly)
    fn load_answers(config: &ConfigAoC) -> (String, String) {
        /// Stored answers in `misc/answers.json`: year -> day -> variant -> part answers
        type AnswerMap = HashMap<String, HashMap<String, HashMap<String, PartAnswers>>>;

        /// The stored answers of one puzzle variant
        #[derive(Clone, Debug, Deserialize)]
        struct PartAnswers {
            pub part1: String,
            pub part2: String,
        }

        let path = PathBuf::from(format!("{}/{JSON_DUMP_DIR}", config.aoc_project_home()))
            .join("answers.json");
        let Ok(file) = File::open(&path) else {
            return Default::default();
        };
        let stored: AnswerMap =
            serde_json::from_reader(file).unwrap_or_else(|e| panic!("Can't parse {path:?}: {e}"));
        let key = config.alt.as_deref().unwrap_or(" ");
        stored
            .get(&Self::YEAR.to_string())
            .and_then(|days| days.get(&Self::DAY.to_string()))
            .and_then(|variants| variants.get(key))
            .map(|parts| (parts.part1.clone(), parts.part2.clone()))
            .unwrap_or_default()
    }
    /// # UNDER THE HOOD.
    /// parse a structured data file, which has some 'blocks' separated with `Self::DELIMITER`
    /// then return `Ok(Self)`.
    fn build(config: ConfigAoC) -> Result<Self, ParseError> {
        let mut instance = Self::default();
        let contents = Self::load_data(config)?;
        instance.prepare(contents.as_str())?;
        Ok(instance)
    }
    /// the solver for part1
    /// ## A typical implementation example
    /// ```ignore
    /// fn part1(&mut self) -> Self::Output1 {
    ///     self.data.iter().filter(|x| !x.is_empty()).count()
    /// }
    /// ```
    fn part1(&mut self) -> Self::Output1;
    /// the solver for part2
    /// ## A typical implementation example
    /// ```ignore
    /// fn part2(&mut self) -> Output2 {
    ///     self.data.iter().filter(|x| !x.is_empty()).map(|x| x * x).sum()
    /// }
    /// ```
    fn part2(&mut self) -> Self::Output2;
    /// returns `String` by serialization in JSON format
    ///
    /// ```ignore
    /// fn serialize(&mut self) -> Option<String> {
    ///      serde_json::to_string(self).ok()
    /// }
    /// ```
    fn serialize(&self) -> Option<String> {
        None
    }
    /// # UNDER THE HOOD
    /// write serialization data generated by `serialize`
    fn dump(&self) {
        let Some(config) = CONFIG.get() else {
            return;
        };
        if !config.serialize {
            return;
        }
        let Ok(output) = config.serialization_filename(Self::YEAR, Self::DAY) else {
            return;
        };
        if let Some(json) = self.serialize() {
            let dir = Path::new(&output).parent().unwrap();
            if !dir.exists() {
                std::fs::create_dir_all(dir)
                    .unwrap_or_else(|_| panic!("fail to create a directory {dir:?}"));
            }
            let mut file =
                File::create(&output).unwrap_or_else(|_| panic!("fail to open {output}"));
            writeln!(file, "{json}").expect("fail to save");
            println!(
                "{}# write JSON data on {}{}",
                color::MAGENTA,
                output,
                color::RESET,
            );
        };
    }
    /// write the given contents to a file specified by the key under misc directory.
    fn dump_to<S: AsRef<str>>(&self, key: &str, contents: S) {
        let config = self.get_config();
        if let Ok(path) = config.serialization_path(Self::YEAR, Self::DAY, key) {
            let dir = std::path::Path::new(&path).parent().unwrap();
            if !dir.exists() {
                std::fs::create_dir_all(dir)
                    .unwrap_or_else(|_| panic!("fail to create a directory {dir:?}"));
            }
            let mut file =
                std::fs::File::create(&path).unwrap_or_else(|_| panic!("fail to open {path:?}"));
            writeln!(file, "{:?}", contents.as_ref()).expect("fail to save");
            println!("{}# write {:?}{}", color::MAGENTA, path, color::RESET,);
        }
    }
    /// # UNDER THE HOOD
    /// read the input, run solver(s), return the results
    fn solve(config: ConfigAoC) -> Answer<Self::Output1, Self::Output2> {
        if CONFIG.get().is_none() {
            CONFIG.set(config.clone()).expect("fail to store config");
        }
        let input = config
            .data_filename(Self::YEAR, Self::DAY)
            .expect("no input");
        let input_short_name = input
            .strip_prefix(&config.aoc_project_home())
            .unwrap_or(&input)
            .trim_start_matches('/')
            .to_string();
        let parse_error = format!("{}failed to parse{}", color::RED, color::RESET);
        match config.part {
            0 => {
                assert!(config.serialize);
                Self::build(config).expect(&parse_error).dump();
                Answer::Dump
            }
            1 => {
                println!(
                    "{}# year: {}, day: {}, part: 1, input: {}{}",
                    color::GREEN,
                    Self::YEAR,
                    Self::DAY,
                    input_short_name,
                    color::RESET,
                );
                let oracle = Self::load_answers(&config).0;
                Answer::Part1(Self::build(config).expect(&parse_error).part1(), oracle)
            }
            2 => {
                println!(
                    "{}# year: {}, day: {}, part: 2, input: {}{}",
                    color::GREEN,
                    Self::YEAR,
                    Self::DAY,
                    input_short_name,
                    color::RESET,
                );
                let oracle = Self::load_answers(&config).1;
                Answer::Part2(Self::build(config).expect(&parse_error).part2(), oracle)
            }
            3 => {
                println!(
                    "{}# year: {}, day: {}, input: {}{}",
                    color::GREEN,
                    Self::YEAR,
                    Self::DAY,
                    input_short_name,
                    color::RESET,
                );
                let oracles = Self::load_answers(&config);
                let beg = Instant::now();
                let mut solver = Self::build(config.clone()).expect(&parse_error);
                let ans1 = solver.clone().part1();
                let ans2 = solver.part2();
                let end = Instant::now();
                Answer::Answers(
                    (ans1, oracles.0),
                    (ans2, oracles.1),
                    (end - beg).as_secs_f64() * 1000.0,
                )
            }
            _ => Answer::None,
        }
    }
    fn get_config(&self) -> &'static ConfigAoC {
        CONFIG.get().unwrap()
    }
}
