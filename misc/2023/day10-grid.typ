#import "@preview/lilaq:0.7.0" as lq
#set page(width: auto, height: auto, margin: 10pt)

#let build_svg(year: int) = {
  let bool_data = json("day10.json");
  let data = bool_data.map(row => row.map(b => if b { 1.0 } else { 0.0 }))
  lq.diagram(
    width: 10cm, height: 10cm,
    lq.colormesh(
      lq.linspace(0, 420, num: 420),
      lq.linspace(0, 420, num: 420),
      data,
      map: color.map.magma
    )
  )
}

#build_svg()
