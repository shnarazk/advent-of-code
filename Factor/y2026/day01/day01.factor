USING: sequences ;
USING:
  arrays assocs combinators io kernel
  math math.parser prettyprint sequences sorting splitting
  aoc.lib.parser
;
IN: aoc.y2026.day01

<PRIVATE

: part1 ( data -- number ) 3 tail* [ first ] map product ;
: part2 ( data -- number ) 3 head [ first ] map product ;

PRIVATE>

: y2026day01 ( str -- answers )
  string>lines [ string>number ] map
  H{ } swap
  [ over inc-at ] each
  >alist
  [ second ] sort-by
  [ part1 ] [ part2 ] bi
  2array
;
