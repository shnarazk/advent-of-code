USING: kernel sequences tools.test
  aoc.y2026.day02.private
;
IN: aoc.y2026.day02

! Factor -e='"aoc.y2026.day02" dup load test'

{ 3 } [ CHAR: g >order ] unit-test

{ 5 } [ 3 4 distance ] unit-test

{ { 1 4 2 } } [ { 1 3 2 } 1 over ++at ] unit-test
