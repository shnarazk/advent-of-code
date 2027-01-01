import AoCLib.Color

-- @[test]
def myTest : IO Unit := do
  if 2 + 2 ≠ 4 then
    throw (IO.userError "Math is broken!")

def main (_args : List String) : IO UInt32 := do
  IO.println s!"{AoCLib.Color.blue}Test driver works.{AoCLib.Color.reset}"
  return 0
