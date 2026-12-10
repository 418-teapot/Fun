module

public import Fun.Common.Error
import Fun.Syntax.Parser
import Fun.Elab.Lower
public import Fun.Runtime.IR
import Fun.Runtime.Eval

namespace Fun.Pipeline

open Fun.Common
open Fun.Syntax
open Fun.Elab
open Fun.Runtime

public def compileSource (src : String) : Except FunError RProgram := do
  let tokens <- tokenize src
  let surf <- parseTokens tokens
  lowerProgram surf

public def runSource (src : String) : Except FunError (Except Trap Value) := do
  let ir <- compileSource src
  .ok (eval ir)

end Fun.Pipeline
