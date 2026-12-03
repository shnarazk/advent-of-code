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
: ++at ( nth sequence -- ) 2dup nth 1 + -rot set-nth ;

: jump-table ( -- table-of-table )
  {
    { { 0 6 } { 5 5 } { 4 4 } { 3 3 } { 2 2 } { 1 1 } }
    { { 1 6 } { 0 5 } { 5 4 } { 4 3 } { 3 2 } { 2 1 } }
    { { 2 6 } { 1 5 } { 0 4 } { 5 3 } { 4 2 } { 3 1 } }
    { { 3 6 } { 2 5 } { 1 4 } { 0 3 } { 5 2 } { 4 1 } }
    { { 4 6 } { 3 5 } { 2 4 } { 1 3 } { 0 2 } { 5 1 } }
    { { 5 6 } { 4 5 } { 3 4 } { 2 3 } { 1 2 } { 0 1 } }
  }
;

: update ( counts table -- actions' jump )
  1 cut -rot first2  ! ( -- remaining-table counts n dist )
  -rot 2dup swap nth ! ( -- remaining-table dist counts n count )
  [
    1 - swap pick set-nth ! ( -- remaining-table dist counts' )
    spin drop             ! ( -- counts' dist )
  ]
  [ 2drop nip swap update ]
  if-zero
; recursive

: part2 ( data -- number )
  ! make occurrence table
  { 0 0 0 0 0 0 } over [ over ++at ] each
  0 swap 2array
  [ drop               ! ( -- { dist actions } )
    first2 over 6 mod  ! ( -- dist actions dist%6 )
    jump-table nth     ! ( -- dist actions table )
    update             ! ( -- dist actions' jump )
    rot + swap         ! ( -- dist' actions' )
    2array
  ]
  reduce
  first
;

PRIVATE>

: y2026day02 ( str -- answers )
  [ CHAR: \n = ] trim
  >array
  [ >order ] map
  [ part1 ] [ part2 ] bi
  2array
;
