USING: splitting ;
USING:
  arrays
  ! accessors
  combinators
  io
  kernel
  math
  ! math.parser
  prettyprint
  regexp
  sequences
  splitting
  ! unicode
  aoc.lib.parser
;
IN: aoc.y2026.day05

<PRIVATE

: part1/line ( line -- number )
  drop 1
; inline

SYMBOL: op-a
SYMBOL: op-m
SYMBOL: op-d
SYMBOL: op-t
SYMBOL: op-oct
SYMBOL: op-bksp

: part2/line ( line -- number )
  drop 2
; inline

: part1 ( data -- number ) [ part1/line ] map sum ;
: part2 ( data -- number ) [ part2/line ] map sum ;

! "[x33]" R/ \[(\d+)\]/ first-match-with-captures

PRIVATE>

: y2026day05 ( str -- answers )
  " \n" split [ empty? ] reject
  [
    {
      { [ dup R/ \[(\d+)\]/ matches? ]
        [ R/ \[(\d+)\]/ first-match-with-captures
          1 swap capture >string string>number
          op-a swap 2array ] }
      { [ dup R/ \[\*(\d+)\]/ matches? ]
        [ R/ \[\*(\d+)\]/ first-match-with-captures
          1 swap capture >string string>number
          op-m swap 2array ] }
      { [ dup R/ \[\/(\d+)\]/ matches? ]
        [ R/ \[\/(\d+)\]/ first-match-with-captures
          1 swap capture >string string>number
          op-d swap 2array ] }
      { [ dup R/ \[(\d+)->(\d+)\]/ matches? ]
        [ R/ \[(\d+)->(\d+)\]/ first-match-with-captures
          [ 1 swap capture >string string>number ]
          [ 2 swap capture >string string>number ]
          bi
          op-t -rot 3array ] }
      { [ dup "[oct]" = ]
        [ drop { op-oct } ] }
      { [ dup "[bksp]" = ]
        [ drop { op-bksp } ] }
      [ drop { } ]
    }
    cond
  ]
  map [ empty? ] reject
  dup ...
  [ part1 ] [ part2 ] bi
  2array
;
