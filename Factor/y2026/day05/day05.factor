USING:
  arrays combinators combinators.short-circuit.smart io kernel
  math math.parser prettyprint regexp sequences sets splitting strings
  aoc.lib.parser
;
IN: aoc.y2026.day05

<PRIVATE

SYMBOL: op-a
SYMBOL: op-m
SYMBOL: op-d
SYMBOL: op-t
SYMBOL: op-oct
SYMBOL: op-bksp

: op-exec ( number op -- number )
  dup first
  { { op-a [ second [ number>string ] bi@ append string>number ] }
    { op-m [ second * ] }
    { op-d [ second /i ] }
    { op-t [
      '[ _ first3 rot drop ! ( -- number from to )
         -rot over =       ! ( -- to number ? )
         [ drop ] [ nip ] if ]
      [ number>string ] dip
      map
      string>number ] }
    { op-oct [ drop >oct string>number ] }
    { op-bksp [ drop 10 /i ] }
  }
  case
;

:: expand1 ( hashset ops init level -- hashset )
  level 3 <
  [ ops
    hashset
    [ init swap op-exec      ! ( hashset op -- hashset number )
      2dup swap adjoin       ! ( -- hashset number )
      ops swap level 1 + expand1 ]
    reduce ]
  [ hashset ]
  if
; recursive

: part1 ( ops -- number )
  'HS{ 0 } swap 0 0 expand1
  members
  sum
;

:: expand2 ( hashset ops init -- hashset )
  ops
  hashset
  [ init swap op-exec ! ( hashset op -- hashset number )
    dup
    { [ 10000 < ] [ pick in? not ] } &&
    [ 2dup swap adjoin       ! ( -- hashset number )
      ops swap expand2 ]
    [ drop ]
    if
  ]
  reduce
; recursive

: part2 ( ops -- number )
  'HS{ 0 } swap 0 expand2
  members
  sum
;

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
          [ 1 swap capture >string 0 swap nth ]
          [ 2 swap capture >string 0 swap nth ]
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
  [ part1 ] [ part2 ] bi
  2array
;
