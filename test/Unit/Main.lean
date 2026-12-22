module

import Runtime
import Core

public def main : IO UInt32 := do
  let okRuntime <- FunTest.Runtime.runTests
  let okCore <- FunTest.Core.runTests
  if okRuntime && okCore then
    IO.println "All unit tests passed."
    return 0
  else
    IO.eprintln "Some unit tests failed."
    return 1
