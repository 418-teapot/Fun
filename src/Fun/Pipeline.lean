module

public import Fun.Common.Error
import Fun.Syntax.Parser
import Fun.Elab.Elaborator
import Fun.Core.Check
import Fun.Lower.Erase
public import Fun.Runtime.IR
import Fun.Runtime.Eval

namespace Fun.Pipeline

open Fun.Common
open Fun.Syntax
open Fun.Elab
open Fun.Core
open Fun.Lower
open Fun.Runtime

public def compileSource (src : String) : Except FunError RProgram := do
  let tokens <- tokenize src
  let surf <- parseTokens tokens
  let coreProg <- elaborateProgram surf
  match checkProgram defaultFuel coreProg with
  | .error e => .error (FunError.core Loc.start (toString e))
  | .ok () =>
    match eraseProgram coreProg with
    | .ok ir => .ok ir
    | .error e => .error (FunError.lower Loc.start (toString e))

public def runSource (src : String) : Except FunError (Except Trap Value) := do
  let ir <- compileSource src
  .ok (eval ir)

end Fun.Pipeline
