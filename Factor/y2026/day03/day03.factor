USING:
  arrays
  ! accessors
  assocs
  combinators
  combinators.short-circuit.smart
  io
  kernel
  math
  prettyprint
  sequences
  splitting
  aoc.lib.parser
;
IN: aoc.y2026.day03

<PRIVATE

:: part1 ( sorted-list -- number )
  sorted-list
  [ sorted-list
    [                   ! ( p0 p1 -- )
      2dup
      { [ = ] [ [ first ] bi@ >= ] [ [ second ] bi@ >= ] } ||
      [ drop f ]
      [| p0 p1 |
        [let
          p1 p0 [ first ] bi@ - p1 p0 [ second ] bi@ - 2array :> v
          p0 first2 v first + 2array :> p2
          p1 first2 v first - 2array :> p3
          { [ v first2 = ]
            [ sorted-list [ p2 = ] find drop ]
            [ sorted-list [ p3 = ] find drop ]
          } &&
          p0 swap ] ]
      if
    ]
    map
    nip
  ]
  map
  [ [ ] filter length ] map sum
;

:: part2 ( sorted-list -- number )
  sorted-list
  [ sorted-list
    [                   ! ( p0 p1 -- )
      2dup
      =
      [ drop f ]
      [| p0 p1 |
        [let
          p1 p0 [ first ] bi@ - p1 p0 [ second ] bi@ - 2array :> v
          p0 first2 [ v second - ] [ v first + ] bi* 2array :> p2
          p1 first2 [ v second - ] [ v first + ] bi* 2array :> p3
          { [ v first2 [ 0 >= ] [ 0 >= ] bi* and ]
            [ v first2 [ 0 = not ] [ 0 = ] bi* or ]
            [ sorted-list [ p2 = ] find drop ]
            [ sorted-list [ p3 = ] find drop ]
          } &&
          p0 swap ] ]
      if
    ]
    map
    nip
  ]
  map
  [ [ ] filter length ] map sum
;

PRIVATE>

: y2026day03 ( str -- answers )
  string>lines [ >array zip-index [ first2 swap CHAR: # = 2array ] map ] map
  zip-index [ first2 swap 2array ] map
  [ first2 [ second ] filter 2array ] map
  [ second empty? ] reject
  [ first2 swap '[ _ [ first ] dip 2array ] map ] map { } join
  ! dup ...
  [ part1 ] [ part2 ] bi
  2array
;
