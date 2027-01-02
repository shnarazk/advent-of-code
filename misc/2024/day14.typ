#import "@preview/lilaq:0.7.0" as lq
#set page(width: auto, height: auto, margin: 10pt)

#let build_graph(year: int) = {
  let data = json("day14.json");
  let ema = data.at("ema")
  let trend = data.at("trend")
  lq.diagram(
    title: [Isolated point ratio],
    width: 10cm, height: 10cm,
    xaxis: (exponent: 0),
    ylabel: text(fill: blue, [Ema (decay rate = 0.9)]),
    ylim: (0.13, 0.21),
    lq.plot(
      lq.linspace(1, ema.len(), num: ema.len()),
      ema,
      mark: none,
    ),
    lq.yaxis(
      position: right,
      lim: (-0, 5),
      label: text(fill: orange, [trend]),
      lq.plot(
        lq.linspace(1, trend.len(), num: trend.len()),
        trend,
        mark: none,
      )
    )
  )
}

#build_graph()
