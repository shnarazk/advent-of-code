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
IN: aoc.y2026.day03

<PRIVATE

: part1 ( sorted-list -- number ) drop 1 ;
: part2 ( sorted-list -- number ) drop 1 ;

PRIVATE>

: y2026day03 ( str -- answers )
  string>lines [ >array zip-index [ first2 swap CHAR: # = 2array ] map ] map
  zip-index [ first2 swap 2array ] map
  [ first2 [ second ] filter 2array ] map
  [ second empty? ] reject
  [ first2 swap '[ _ [ first ] dip 2array ] map ] map { } join
  dup ...
  [ part1 ] [ part2 ] bi
  2array
;
