#import "@preview/lilaq:0.7.0" as lq
#let year = int(sys.inputs.at("year", default: 2026))
#set page(width: auto, height: auto, margin: 10pt)

#let build_graph(year: int) = {
  let data = json(str(year) + "/stats_rust.json");
  lq.diagram(
    width: 10cm,
    title: [Advent of Code #year in Rust: Execution Time Distribution],
    xlabel: [Execution Time (ms, log scale)],
    legend: (position: right + top),
    margin: (top: 20%),
    xaxis: (
      ticks: data.hist.map(i => $10^(#str(i.at(0)))$).enumerate(),
      subticks: none
    ),
    yaxis: none,
    lq.yaxis(
      position: left,
      label: [Count],
      lim: (0, 10),
      lq.bar(
        data.hist.map(a => a.at(0) + 0.5), data.hist.map(a => a.at(1)),
        fill: orange.lighten(40%),
        label: [Histogram (Rust)]
      )
    ),
    lq.yaxis(
      position: right,
      label: [Kernel Density Estimate],
      lim: (0.0, 0.5),
      lq.plot(
        data.kde.map(a => a.at(0)),
        data.kde.map(a => a.at(1)),
        smooth: true,
        label: [KDE (Rust)],
        color: orange, stroke: 1pt, mark-size: 6pt,
      )
    )
  )
}

#build_graph(year: year)
