module

public import Fun.Common.Loc

namespace Fun.Common

public inductive ErrorKind where
  | lex
  | parse
  | elabErr
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ErrorKind

@[expose] public def label : ErrorKind -> String
  | .lex     => "lex"
  | .parse   => "parse"
  | .elabErr => "elab"

public instance : ToString ErrorKind where
  toString := label

end ErrorKind

public structure FunError where
  kind    : ErrorKind
  loc     : Loc
  message : String
  deriving Repr, BEq, Inhabited

namespace FunError

@[expose] public def lex (loc : Loc) (message : String) : FunError :=
  { kind := .lex, loc, message }

@[expose] public def parse (loc : Loc) (message : String) : FunError :=
  { kind := .parse, loc, message }

@[expose] public def elabError (loc : Loc) (message : String) : FunError :=
  { kind := .elabErr, loc, message }

public def format (err : FunError) : String :=
  s!"{err.loc}: {err.kind} error: {err.message}"

public instance : ToString FunError where
  toString := format

end FunError

end Fun.Common
