module

import Fun.Syntax.Parser
import Fun.Pipeline
import tools.Verify

open Fun.Pipeline
open Fun.Syntax
open Fun.Runtime
open Tools.Verify

private def printUsage : IO Unit := do
  IO.eprintln
    ("Usage: fun [--dump-ast | --dump-ir | --verify-diagnostics] " ++
      "<file.fun>")

private def readSource (path : String) : IO (Option String) := do
  if path.startsWith "-" then
    printUsage
    return none
  try
    let src <- IO.FS.readFile path
    return some src
  catch e =>
    IO.eprintln s!"error reading `{path}`: {e}"
    return none

private def dumpAstAndReport (src : String) : IO UInt32 := do
  match parseSource src with
  | .ok prog =>
    IO.println prog.dump
    return 0
  | .error err =>
    IO.eprintln (toString err)
    return 1

private def dumpIrAndReport (src : String) : IO UInt32 := do
  match compileSource src with
  | .ok ir =>
    IO.println ir.dump
    return 0
  | .error err =>
    IO.eprintln (toString err)
    return 1

private def runAndReport (src : String) : IO UInt32 := do
  match runSource src with
  | .ok (.ok val) =>
    IO.println (toString val)
    return 0
  | .ok (.error trap) =>
    IO.println (toString trap)
    return 0
  | .error err =>
    IO.eprintln (toString err)
    return 1

private def verifyAndReport (src : String) : IO UInt32 := do
  match verifyDiagnostics src with
  | .ok () => return 0
  | .error msg =>
    IO.eprintln msg
    return 1

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--dump-ast", path] =>
    match <- readSource path with
    | some src => dumpAstAndReport src
    | none => return 1
  | ["--dump-ir", path] =>
    match <- readSource path with
    | some src => dumpIrAndReport src
    | none => return 1
  | ["--verify-diagnostics", path] =>
    match <- readSource path with
    | some src => verifyAndReport src
    | none => return 1
  | [path] =>
    match <- readSource path with
    | some src => runAndReport src
    | none => return 1
  | _ =>
    printUsage
    return 1
