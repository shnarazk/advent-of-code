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

! `inc-at` for array
: ++at ( nth sequence -- )
  2dup nth 1 + -rot set-nth
;

: part2 ( data -- number )
  ! make occurrence table
  { 0 0 0 0 0 0 } over [ over ++at ] each
  0 swap 2array
  [ drop
    dup first
    drop
  ]
  reduce
  ...
  1
;

PRIVATE>

: y2026day02 ( str -- answers )
  [ CHAR: \n = ] trim
  >array
  [ >order ] map
  [ part1 ] [ part2 ] bi
  2array
;
