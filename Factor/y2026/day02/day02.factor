USING: combinators.short-circuit ;
USING:
  arrays
  ! accessors
  combinators
  io
  kernel
  math
  ! math.parser
  prettyprint
  sequences
  splitting
  ! unicode
  aoc.lib.parser
;
IN: aoc.y2026.day02

<PRIVATE

: >order ( char -- number )
  {
    { CHAR: r [ 0 ] }
    { CHAR: o [ 1 ] }
    { CHAR: y [ 2 ] }
    { CHAR: g [ 3 ] }
    { CHAR: b [ 4 ] }
    { CHAR: v [ 5 ] }
  } case
;

:: distance ( color position -- distance )
  [let position 6 mod :> m
    m color <
    [ color ]
    [ 6 color + ]
    if
    m -
  ]
;

: part1 ( data -- number )
  0
  [ over distance + ]
  reduce
;

: part2 ( data -- number ) drop 2 ;

PRIVATE>

: y2026day02 ( str -- answers )
  [ CHAR: \n = ] trim
  >array
  [ >order ] map
  [ part1 ] [ part2 ] bi
  2array
;
