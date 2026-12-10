module

import Runtime

public def main : IO UInt32 := do
  let ok <- FunTest.Runtime.runTests
  if ok then
    IO.println "All unit tests passed."
    return 0
  else
    IO.eprintln "Some unit tests failed."
    return 1
