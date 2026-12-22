module

public import Fun.Syntax.Surface
public import Fun.Syntax.Lexer

namespace Fun.Syntax

open Fun.Common

namespace Parser

private structure Res (A : Type) (tokens : Array Token) (start : Nat) where
  val  : A
  next : Nat
  hLe  : start <= next
  hBnd : next <= tokens.size

private def peekAt (tokens : Array Token) (pos : Nat) : Token :=
  if h : pos < tokens.size then
    tokens[pos]
  else
    let loc :=
      if h0 : 0 < tokens.size then tokens[tokens.size - 1].loc else Loc.start
    { kind := .eof, loc }

private def expectKind (tokens : Array Token) (pos : Nat)
    (expected : TokenKind) (what : String) :
    Except FunError
      (Prod Loc { p : Nat // And (pos < p) (p <= tokens.size) }) :=
  if h : pos < tokens.size then
    let tok := tokens[pos]
    if tok.kind == expected then
      .ok (tok.loc, Subtype.mk (pos + 1) (by omega))
    else
      let msg := s!"expected {what}, found {tok.kind.describe}"
      .error (FunError.parse tok.loc msg)
  else
    let loc := (peekAt tokens pos).loc
    .error (FunError.parse loc s!"expected {what}, found end of file")

private def expectIdent (tokens : Array Token) (pos : Nat) (what : String) :
    Except FunError
      (Prod Loc
        (Prod String { p : Nat // And (pos < p) (p <= tokens.size) })) :=
  if h : pos < tokens.size then
    let tok := tokens[pos]
    match tok.kind with
    | .ident name => .ok (tok.loc, name, Subtype.mk (pos + 1) (by omega))
    | _ =>
      let msg := s!"expected {what}, found {tok.kind.describe}"
      .error (FunError.parse tok.loc msg)
  else
    let loc := (peekAt tokens pos).loc
    .error (FunError.parse loc s!"expected {what}, found end of file")

-- Precedence-ranked mutual recursion over `(tokens.size - pos, rank)`,
-- without fuel.
mutual
  private def parseExpr (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Res SExpr tokens pos) := do
    let r <- parseSum tokens pos hPos
    .ok { val := r.val, next := r.next, hLe := r.hLe, hBnd := r.hBnd }
  termination_by (tokens.size - pos) * 10 + 6

  private def parseSum (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Res SExpr tokens pos) := do
    let first <- parseDiv tokens pos hPos
    have _h1 : tokens.size - first.next <= tokens.size - pos := by
      have := first.hLe; omega
    let tail <- parseSumTail tokens first.next first.hBnd first.val
    .ok {
      val := tail.val
      next := tail.next
      hLe := Nat.le_trans first.hLe tail.hLe
      hBnd := tail.hBnd
    }
  termination_by (tokens.size - pos) * 10 + 5

  private def parseSumTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) (lhs : SExpr) :
      Except FunError (Res SExpr tokens pos) := do
    if h : pos < tokens.size then
      let tok := tokens[pos]
      if tok.kind == .plus then
        let pos1 := pos + 1
        have h1 : pos1 <= tokens.size := by omega
        let rhs <- parseDiv tokens pos1 h1
        let combined := SExpr.bin lhs.loc .add lhs rhs.val
        have _hTerm : tokens.size - rhs.next < tokens.size - pos := by
          have := rhs.hLe; omega
        let rest <- parseSumTail tokens rhs.next rhs.hBnd combined
        .ok {
          val := rest.val
          next := rest.next
          hLe := by have := rhs.hLe; have := rest.hLe; omega
          hBnd := rest.hBnd
        }
      else
        .ok { val := lhs, next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
    else
      .ok { val := lhs, next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
  termination_by (tokens.size - pos) * 10 + 4

  private def parseDiv (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Res SExpr tokens pos) := do
    let first <- parseAtom tokens pos hPos
    have _h1 : tokens.size - first.next <= tokens.size - pos := by
      have := first.hLe; omega
    let tail <- parseDivTail tokens first.next first.hBnd first.val
    .ok {
      val := tail.val
      next := tail.next
      hLe := Nat.le_trans first.hLe tail.hLe
      hBnd := tail.hBnd
    }
  termination_by (tokens.size - pos) * 10 + 3

  private def parseDivTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) (lhs : SExpr) :
      Except FunError (Res SExpr tokens pos) := do
    if h : pos < tokens.size then
      let tok := tokens[pos]
      if tok.kind == .slash then
        let pos1 := pos + 1
        have h1 : pos1 <= tokens.size := by omega
        let rhs <- parseAtom tokens pos1 h1
        let combined := SExpr.bin lhs.loc .div lhs rhs.val
        have _hTerm : tokens.size - rhs.next < tokens.size - pos := by
          have := rhs.hLe; omega
        let rest <- parseDivTail tokens rhs.next rhs.hBnd combined
        .ok {
          val := rest.val
          next := rest.next
          hLe := by have := rhs.hLe; have := rest.hLe; omega
          hBnd := rest.hBnd
        }
      else
        .ok { val := lhs, next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
    else
      .ok { val := lhs, next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
  termination_by (tokens.size - pos) * 10 + 2

  private def parseAtom (tokens : Array Token) (pos : Nat)
      (_hPos : pos <= tokens.size) :
      Except FunError (Res SExpr tokens pos) := do
    if h : pos < tokens.size then
      let tok := tokens[pos]
      match tok.kind with
      | .intLit n =>
        .ok {
          val := .num tok.loc n
          next := pos + 1
          hLe := by omega
          hBnd := by omega
        }
      | .kwTrue =>
        .ok {
          val := .boolLit tok.loc true
          next := pos + 1
          hLe := by omega
          hBnd := by omega
        }
      | .kwFalse =>
        .ok {
          val := .boolLit tok.loc false
          next := pos + 1
          hLe := by omega
          hBnd := by omega
        }
      | .lparen =>
        let pos1 := pos + 1
        have h1 : pos1 <= tokens.size := by omega
        let inner <- parseExpr tokens pos1 h1
        let (_, rp) <- expectKind tokens inner.next .rparen "`)`"
        .ok {
          val := inner.val
          next := rp.val
          hLe := by have := inner.hLe; have := rp.property.1; omega
          hBnd := rp.property.2
        }
      | .ident name =>
        if h1 : pos + 1 < tokens.size then
          let tokNext := tokens[pos + 1]
          if tokNext.kind == .lparen then
            let posArgs := pos + 2
            have hArgs : posArgs <= tokens.size := by omega
            if hClose : posArgs < tokens.size then
              if tokens[posArgs].kind == .rparen then
                .ok {
                  val := .call tok.loc name []
                  next := posArgs + 1
                  hLe := by omega
                  hBnd := by omega
                }
              else
                let argsRes <- parseCallParams tokens posArgs hArgs
                let (_, rp) <- expectKind tokens argsRes.next .rparen "`)`"
                .ok {
                  val := .call tok.loc name argsRes.val
                  next := rp.val
                  hLe := by have := argsRes.hLe; have := rp.property.1; omega
                  hBnd := rp.property.2
                }
            else
              let msg := "expected argument or `)`"
              .error (FunError.parse (peekAt tokens posArgs).loc msg)
          else
            .ok {
              val := .var tok.loc name
              next := pos + 1
              hLe := by omega
              hBnd := by omega
            }
        else
          .ok {
            val := .var tok.loc name
            next := pos + 1
            hLe := by omega
            hBnd := by omega
          }
      | _ =>
        let msg := s!"expected expression, found {tok.kind.describe}"
        .error (FunError.parse tok.loc msg)
    else
      let msg := "expected expression, found end of file"
      .error (FunError.parse (peekAt tokens pos).loc msg)
  termination_by (tokens.size - pos) * 10 + 1

  private def parseCallArg (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) :
      Except FunError (Res SCallArg tokens pos) := do
    if h : pos < tokens.size then
      let tok := tokens[pos]
      if tok.kind == .kwUsing then
        let pos1 := pos + 1
        have h1 : pos1 <= tokens.size := by omega
        let e <- parseExpr tokens pos1 h1
        .ok {
          val := { loc := tok.loc, isUsing := true, expr := e.val }
          next := e.next
          hLe := by have := e.hLe; omega
          hBnd := e.hBnd
        }
      else
        let e <- parseExpr tokens pos hPos
        .ok {
          val := { loc := e.val.loc, isUsing := false, expr := e.val }
          next := e.next
          hLe := e.hLe
          hBnd := e.hBnd
        }
    else
      let msg := "expected argument, found end of file"
      .error (FunError.parse (peekAt tokens pos).loc msg)
  termination_by (tokens.size - pos) * 10 + 7

  private def parseCallParams (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) :
      Except FunError (Res (List SCallArg) tokens pos) := do
    let first <- parseCallArg tokens pos hPos
    have _h1 : tokens.size - first.next <= tokens.size - pos := by
      have := first.hLe; omega
    let tail <- parseCallParamsTail tokens first.next first.hBnd
    .ok {
      val := first.val :: tail.val
      next := tail.next
      hLe := Nat.le_trans first.hLe tail.hLe
      hBnd := tail.hBnd
    }
  termination_by (tokens.size - pos) * 10 + 9

  private def parseCallParamsTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) :
      Except FunError (Res (List SCallArg) tokens pos) := do
    if h : pos < tokens.size then
      if tokens[pos].kind == .comma then
        let pos1 := pos + 1
        have h1 : pos1 <= tokens.size := by omega
        if hClose : pos1 < tokens.size then
          if tokens[pos1].kind == .rparen then
            .ok { val := [], next := pos1, hLe := by omega, hBnd := h1 }
          else
            let nextArg <- parseCallArg tokens pos1 h1
            have _hTerm : tokens.size - nextArg.next < tokens.size - pos := by
              have := nextArg.hLe; omega
            let rest <- parseCallParamsTail tokens nextArg.next nextArg.hBnd
            .ok {
              val := nextArg.val :: rest.val
              next := rest.next
              hLe := by have := nextArg.hLe; have := rest.hLe; omega
              hBnd := rest.hBnd
            }
        else
          .ok { val := [], next := pos1, hLe := by omega, hBnd := h1 }
      else
        .ok { val := [], next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
    else
      .ok { val := [], next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
  termination_by (tokens.size - pos) * 10 + 8
end

private def parseTypeExpr (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) : Except FunError (Res SExpr tokens pos) :=
  parseExpr tokens pos hPos

private def parseBlockBody (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) : Except FunError (Res SExpr tokens pos) := do
  if h : pos < tokens.size then
    let tok := tokens[pos]
    if tok.kind == .kwLet then
      let pos1 := pos + 1
      let (isUsing, posNameStart) :
          Prod Bool { p : Nat // pos < p } :=
        if hU : pos1 < tokens.size then
          if tokens[pos1].kind == .kwUsing then
            (true, Subtype.mk (pos1 + 1) (by omega))
          else
            (false, Subtype.mk pos1 (by omega))
        else
          (false, Subtype.mk pos1 (by omega))
      let (_, name, pName) <-
        expectIdent tokens posNameStart.val "variable name"
      let (_, pColon) <- expectKind tokens pName.val .colon "`:`"
      let ty <- parseTypeExpr tokens pColon.val pColon.property.2
      let (_, pEq) <- expectKind tokens ty.next .eq "`=`"
      let val <- parseExpr tokens pEq.val pEq.property.2
      let (_, pSemi) <- expectKind tokens val.next .semi "`;`"
      have _hTerm : tokens.size - pSemi.val < tokens.size - pos := by
        have := posNameStart.property
        have := pName.property.1
        have := pColon.property.1
        have := ty.hLe
        have := pEq.property.1
        have := val.hLe
        have := pSemi.property.1
        omega
      let body <- parseBlockBody tokens pSemi.val pSemi.property.2
      .ok {
        val := .letIn tok.loc isUsing name ty.val val.val body.val
        next := body.next
        hLe := by
          have := posNameStart.property
          have := pName.property.1
          have := pColon.property.1
          have := ty.hLe
          have := pEq.property.1
          have := val.hLe
          have := pSemi.property.1
          have := body.hLe
          omega
        hBnd := body.hBnd
      }
    else
      parseExpr tokens pos hPos
  else
    let msg := "expected block body expression"
    .error (FunError.parse (peekAt tokens pos).loc msg)
termination_by tokens.size - pos

private def parseBlock (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) : Except FunError (Res SExpr tokens pos) := do
  let (_, pOpen) <- expectKind tokens pos .lbrace "`{`"
  let body <- parseBlockBody tokens pOpen.val pOpen.property.2
  let (_, pClose) <- expectKind tokens body.next .rbrace "`}`"
  .ok {
    val := body.val
    next := pClose.val
    hLe := by
      have := pOpen.property.1
      have := body.hLe
      have := pClose.property.1
      omega
    hBnd := pClose.property.2
  }

private def parseParam (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) : Except FunError (Res SParam tokens pos) := do
  let (loc, kind, posName) :
      Prod Loc (Prod ParamKind { p : Nat // pos <= p }) :=
    if h : pos < tokens.size then
      let tok := tokens[pos]
      match tok.kind with
      | .kwComptime =>
        (tok.loc, ParamKind.comptime, Subtype.mk (pos + 1) (by omega))
      | .kwUsing =>
        (tok.loc, ParamKind.using, Subtype.mk (pos + 1) (by omega))
      | _           => (tok.loc, ParamKind.value, Subtype.mk pos (by omega))
    else
      ((peekAt tokens pos).loc, ParamKind.value, Subtype.mk pos (by omega))
  let (nameLoc, name, pName) <- expectIdent tokens posName.val "parameter name"
  let paramLoc := if kind == .value then nameLoc else loc
  let (_, pColon) <- expectKind tokens pName.val .colon "`:`"
  let ty <- parseTypeExpr tokens pColon.val pColon.property.2
  .ok {
    val := { loc := paramLoc, kind, name, ty := ty.val }
    next := ty.next
    hLe := by
      have := posName.property
      have := pName.property.1
      have := pColon.property.1
      have := ty.hLe
      omega
    hBnd := ty.hBnd
  }

private def parseParamsTail (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) :
    Except FunError (Res (List SParam) tokens pos) := do
  if h : pos < tokens.size then
    if tokens[pos].kind == .comma then
      let pos1 := pos + 1
      if hClose : pos1 < tokens.size then
        if tokens[pos1].kind == .rparen then
          .ok { val := [], next := pos1, hLe := by omega, hBnd := by omega }
        else
          let p <- parseParam tokens pos1 (by omega)
          have _hTerm : tokens.size - p.next < tokens.size - pos := by
            have := p.hLe; omega
          let rest <- parseParamsTail tokens p.next p.hBnd
          .ok {
            val := p.val :: rest.val
            next := rest.next
            hLe := by have := p.hLe; have := rest.hLe; omega
            hBnd := rest.hBnd
          }
      else
        .ok { val := [], next := pos1, hLe := by omega, hBnd := by omega }
    else
      .ok { val := [], next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
  else
    .ok { val := [], next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
termination_by tokens.size - pos

private def parseParams (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) :
    Except FunError (Res (List SParam) tokens pos) := do
  if h : pos < tokens.size then
    if tokens[pos].kind == .rparen then
      .ok { val := [], next := pos, hLe := Nat.le_refl pos, hBnd := hPos }
    else
      let first <- parseParam tokens pos hPos
      let rest <- parseParamsTail tokens first.next first.hBnd
      .ok {
        val := first.val :: rest.val
        next := rest.next
        hLe := Nat.le_trans first.hLe rest.hLe
        hBnd := rest.hBnd
      }
  else
    .error (FunError.parse (peekAt tokens pos).loc "expected parameter or `)`")

private def parseFunction (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) : Except FunError (Res SFunc tokens pos) := do
  let tok := peekAt tokens pos
  let (loc, isExposed, pFun) :
      Prod Loc
        (Prod Bool { p : Nat // And (pos < p) (p <= tokens.size) }) <-
    if tok.kind == .kwExpose then
      let (_, pf) <- expectKind tokens (pos + 1) .kwFun "`fun`"
      .ok (tok.loc, true,
        Subtype.mk pf.val
          (And.intro (by have := pf.property.1; omega) pf.property.2))
    else
      let (fLoc, pf) <- expectKind tokens pos .kwFun "`fun`"
      .ok (fLoc, false, pf)
  let (_, name, pName) <- expectIdent tokens pFun.val "function name"
  let (_, pLP) <- expectKind tokens pName.val .lparen "`(`"
  let params <- parseParams tokens pLP.val pLP.property.2
  let (_, pRP) <- expectKind tokens params.next .rparen "`)`"
  let (_, pArrow) <- expectKind tokens pRP.val .arrow "`->`"
  let retTy <- parseTypeExpr tokens pArrow.val pArrow.property.2
  let body <- parseBlock tokens retTy.next retTy.hBnd
  .ok {
    val := {
      loc
      isExposed
      name
      params := params.val
      retTy := retTy.val
      body := body.val
    }
    next := body.next
    hLe := by
      have := pFun.property.1
      have := pName.property.1
      have := pLP.property.1
      have := params.hLe
      have := pRP.property.1
      have := pArrow.property.1
      have := retTy.hLe
      have := body.hLe
      omega
    hBnd := body.hBnd
  }

private def parseFunctionsTail (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) : Except FunError (List SFunc) := do
  let tok := peekAt tokens pos
  match tok.kind with
  | .eof => .ok []
  | .kwFun | .kwExpose =>
    let f <- parseFunction tokens pos hPos
    if hAdv : pos < f.next then
      have _hTerm : tokens.size - f.next < tokens.size - pos := by
        have := f.hBnd; omega
      let rest <- parseFunctionsTail tokens f.next f.hBnd
      .ok (f.val :: rest)
    else
      .error (FunError.parse tok.loc "internal parser error")
  | _ =>
    let msg :=
      s!"expected `fun`, `expose`, or end of file, found {tok.kind.describe}"
    .error (FunError.parse tok.loc msg)
termination_by tokens.size - pos

end Parser

public def parseTokens (tokens : Array Token) : Except FunError SProgram := do
  let tok := Parser.peekAt tokens 0
  if tok.kind == .eof then
    .error (FunError.parse tok.loc "expected at least one function definition")
  else
    let first <- Parser.parseFunction tokens 0 (Nat.zero_le _)
    let rest <- Parser.parseFunctionsTail tokens first.next first.hBnd
    .ok { funcs := first.val :: rest }

public def parseSource (src : String) : Except FunError SProgram := do
  let tokens <- tokenize src
  parseTokens tokens

end Fun.Syntax
