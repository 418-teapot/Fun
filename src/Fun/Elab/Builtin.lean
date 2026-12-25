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

public def preludeTypeVal : String -> Option BuiltinType
  | "Type"  => some { term := .space 0, ty := .space 1 }
  | "bool"  => some { term := .boolTy, ty := .space 0 }
  | "unit"  => some { term := .unitTy, ty := .space 0 }
  | "never" => some { term := .neverTy, ty := .space 0 }
  | "Trap"  => some { term := trapTyTerm, ty := .cap }
  | name    =>
    match Fun.Common.IntType.fromName name with
    | some ty => some { term := .intTy ty, ty := .space 0 }
    | none    => none

public def preludeBinOp : String -> Option CoreBinOp
  | "wrapping_add" => some .wrappingAdd
  | "wrapping_sub" => some .wrappingSub
  | "wrapping_mul" => some .wrappingMul
  | _              => none

public def isPreludeFunc (name : String) : Bool :=
  (preludeBinOp name).isSome

end Fun.Elab
