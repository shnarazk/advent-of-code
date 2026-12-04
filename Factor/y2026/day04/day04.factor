USING:
  arrays assocs combinators io kernel
  math prettyprint sequences splitting
  aoc.lib.parser
;
IN: aoc.y2026.day04

<PRIVATE

:: part1/line ( line n -- number )
  n CHAR: ? <repetition> >array
  line zip-index swap
  [ { { [ dup first CHAR: ? = ] [ drop ] }
      { [ dup second n mod pick nth CHAR: ? = ]
        [ first2 n mod pick set-nth ] }
      { [ dup pick [ first2 n mod ] dip nth = ]
        [ drop ] }
      [ second n mod CHAR: \u000020 swap pick set-nth ]
    }
    cond
  ]
  reduce
  [ CHAR: \u000020 = ] any?
  [ line n 1 + part1/line ]
  [ n ]
  if
; recursive

: part1 ( data -- number ) [ 1 part1/line ] map sum ;
: part2 ( data -- number ) { } join 1 part1/line ;

PRIVATE>

: y2026day04 ( str -- answers )
  string>lines
  [ part1 ] [ part2 ] bi
  2array
;
