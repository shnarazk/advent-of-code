#import "@preview/lilaq:0.7.0" as lq
#set page(width: auto, height: auto, margin: 10pt)

#let build_svg(year: int) = {
  let data = json("day18.json");
  let m1 = data.at("line")
  let height = m1.map(point => point.at(0)).reduce(calc.max)
  let width = m1.map(point => point.at(1)).reduce(calc.max)
  let farest = m1.len()
  let grid = array.range(0, height).map(h => array.range(0, width).map(p => 0))
  for (n, (i, j)) in m1.enumerate() {
    let val = (farest - n) / farest
    grid.at(i - 1).at(j - 1) = val
  }
  lq.diagram(
    width: 10cm, height: 10cm,
    lq.colormesh(
      lq.linspace(1, width,  num: width),
      lq.linspace(1, height, num: height),
      grid,
      map: color.map.magma,
      interpolation: "pixelated"
    )
  )
}

#build_svg()
