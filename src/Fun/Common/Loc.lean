module

namespace Fun.Common

/-- Source location with 0-based byte/char offset and 1-based line/column. -/
public structure Loc where
  offset : Nat
  line   : Nat
  col    : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Loc

@[expose] public def start : Loc :=
  { offset := 0, line := 1, col := 1 }

@[expose] public def format (loc : Loc) : String :=
  s!"{loc.line}:{loc.col}"

public instance : ToString Loc where
  toString := format

end Loc

end Fun.Common
