module

public import Fun.Core.NbE

namespace Fun.Elab

open Fun.Core

public def trapCapId : Nat := 0

public def trapTyTerm : Term := .capRef trapCapId

public def trapTyVal : Val := .capRef trapCapId

public def initialCaps : Array CCapDecl :=
  #[{ name := "Trap", fields := [] }]

public structure BuiltinType where
  term : Term
  ty   : Val

public structure BuiltinBinOp where
  op        : CoreBinOp
  needsTrap : Bool

public def preludeTypeVal : String -> Option BuiltinType
  | "Type" => some { term := .space 0, ty := .space 1 }
  | "u64"  => some { term := .u64Ty, ty := .space 0 }
  | "bool" => some { term := .boolTy, ty := .space 0 }
  | "Trap" => some { term := trapTyTerm, ty := .cap }
  | _      => none

public def preludeBinOp : String -> Option BuiltinBinOp
  | "wrapping_add" => some { op := .wrappingAdd, needsTrap := false }
  | "checked_add"  => some { op := .checkedAdd, needsTrap := true }
  | "checked_div"  => some { op := .checkedDiv, needsTrap := true }
  | _              => none

public def isPreludeFunc (name : String) : Bool :=
  (preludeBinOp name).isSome

end Fun.Elab
