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

private structure Adv (A : Type) (tokens : Array Token) (start : Nat) where
  val  : A
  next : Nat
  hLt  : start < next
  hBnd : next <= tokens.size

private structure TokVal (A : Type) where
  loc : Loc
  val : A

private def Res.pure {A : Type} {tokens : Array Token} (val : A) (pos : Nat)
    (hBnd : pos <= tokens.size) : Res A tokens pos :=
  { val, next := pos, hLe := Nat.le_refl pos, hBnd }

private def Res.map {A B : Type} {tokens : Array Token} {pos : Nat}
    (r : Res A tokens pos) (f : A -> B) : Res B tokens pos :=
  { val := f r.val, next := r.next, hLe := r.hLe, hBnd := r.hBnd }

private def Res.lift {A : Type} {tokens : Array Token} {p0 p1 : Nat}
    (h : p0 <= p1) (r : Res A tokens p1) : Res A tokens p0 :=
  { val := r.val, next := r.next, hLe := Nat.le_trans h r.hLe, hBnd := r.hBnd }

private def Adv.toRes {A : Type} {tokens : Array Token} {pos : Nat}
    (r : Adv A tokens pos) : Res A tokens pos :=
  { val := r.val, next := r.next, hLe := Nat.le_of_lt r.hLt, hBnd := r.hBnd }

private def Adv.map {A B : Type} {tokens : Array Token} {pos : Nat}
    (r : Adv A tokens pos) (f : A -> B) : Adv B tokens pos :=
  { val := f r.val, next := r.next, hLt := r.hLt, hBnd := r.hBnd }

private def Adv.lift {A : Type} {tokens : Array Token} {p0 p1 : Nat}
    (h : p0 < p1) (r : Res A tokens p1) : Adv A tokens p0 :=
  { val := r.val, next := r.next,
    hLt := Nat.lt_of_lt_of_le h r.hLe, hBnd := r.hBnd }

private def Adv.liftAdv {A : Type} {tokens : Array Token} {p0 p1 : Nat}
    (h : p0 <= p1) (r : Adv A tokens p1) : Adv A tokens p0 :=
  { val := r.val, next := r.next,
    hLt := Nat.lt_of_le_of_lt h r.hLt, hBnd := r.hBnd }

private def peekAt (tokens : Array Token) (pos : Nat) : Token :=
  if h : pos < tokens.size then
    tokens[pos]
  else
    let loc :=
      if h0 : 0 < tokens.size then tokens[tokens.size - 1].loc else Loc.start
    { kind := .eof, loc }

private def consumeMap? {A : Type} (tokens : Array Token) (pos : Nat)
    (f : TokenKind -> Option A) : Option (Adv (TokVal A) tokens pos) :=
  if h : pos < tokens.size then
    let tok := tokens[pos]
    match f tok.kind with
    | some v =>
      some {
        val := { loc := tok.loc, val := v }
        next := pos + 1
        hLt := by omega
        hBnd := by omega
      }
    | none => none
  else
    none

private def consumeKind? (tokens : Array Token) (pos : Nat)
    (expected : TokenKind) : Option (Adv Loc tokens pos) :=
  (consumeMap? tokens pos fun k =>
    if k == expected then some () else none).map (fun r =>
      r.map (fun t => t.loc))

private def expectMap {A : Type} (tokens : Array Token) (pos : Nat)
    (what : String) (f : TokenKind -> Option A) :
    Except FunError (Adv (TokVal A) tokens pos) :=
  if h : pos < tokens.size then
    let tok := tokens[pos]
    match f tok.kind with
    | some v =>
      .ok { val := { loc := tok.loc, val := v }, next := pos + 1,
            hLt := by omega, hBnd := by omega }
    | none =>
      let msg := s!"expected {what}, found {tok.kind.describe}"
      .error (FunError.parse tok.loc msg)
  else
    let loc := (peekAt tokens pos).loc
    .error (FunError.parse loc s!"expected {what}, found end of file")

private def expectKind (tokens : Array Token) (pos : Nat)
    (expected : TokenKind) (what : String) :
    Except FunError (Adv Loc tokens pos) :=
  (expectMap tokens pos what fun k =>
    if k == expected then some () else none).map (fun r =>
      r.map (fun t => t.loc))

private def expectIdent (tokens : Array Token) (pos : Nat) (what : String) :
    Except FunError (Adv (TokVal String) tokens pos) :=
  expectMap tokens pos what fun
    | .ident name => some name
    | _           => none

private def cmpOpOfKind : TokenKind -> Option BinOp
  | .eqeq   => some .eq
  | .bangEq => some .ne
  | .lt     => some .lt
  | .le     => some .le
  | .gt     => some .gt
  | .ge     => some .ge
  | _       => none

private inductive Prec where
  | unary
  | mul
  | sum
  | cmp
  | and
  | or
  deriving DecidableEq

private def Prec.rank : Prec -> Nat
  | .unary => 0
  | .mul   => 1
  | .sum   => 2
  | .cmp   => 3
  | .and   => 4
  | .or    => 5

private def Prec.next : Prec -> Prec
  | .or    => .and
  | .and   => .cmp
  | .cmp   => .sum
  | .sum   => .mul
  | .mul   => .unary
  | .unary => .unary

private theorem Prec.next_rank_lt {lvl : Prec}
    (h1 : Not ((lvl == .unary) = true)) (h2 : Not ((lvl == .cmp) = true)) :
    lvl.next.rank < lvl.rank := by
  cases lvl <;> simp_all [Prec.next, Prec.rank]

private def binOpForLevel (lvl : Prec) (k : TokenKind) : Option BinOp :=
  match lvl, k with
  | .or,  .orOr    => some .or
  | .and, .andAnd  => some .and
  | .sum, .plus    => some .add
  | .sum, .minus   => some .sub
  | .mul, .star    => some .mul
  | .mul, .slash   => some .div
  | .mul, .percent => some .rem
  | _,    _        => none

private def parseCommaListTail {A : Type} (tokens : Array Token) (start : Nat)
    (pos : Nat) (hStart : start <= pos) (hPos : pos <= tokens.size)
    (closeKind : TokenKind)
    (elem : (p : Nat) -> start < p -> p <= tokens.size ->
      Except FunError (Res A tokens p)) :
    Except FunError (Res (List A) tokens pos) := do
  match consumeKind? tokens pos .comma with
  | some c =>
    if c.next == tokens.size || (peekAt tokens c.next).kind == closeKind then
      .ok { val := [], next := c.next,
            hLe := Nat.le_of_lt c.hLt, hBnd := c.hBnd }
    else
      let item <- elem c.next (by have := c.hLt; omega) c.hBnd
      have _hTerm : tokens.size - item.next < tokens.size - pos := by
        have := c.hLt; have := c.hBnd; have := item.hLe; omega
      let rest <- parseCommaListTail tokens start item.next
        (by have := c.hLt; have := item.hLe; omega) item.hBnd closeKind elem
      .ok (rest.lift (by have := c.hLt; have := item.hLe; omega)
        |>.map (fun xs => item.val :: xs))
  | none =>
    .ok (Res.pure [] pos hPos)
termination_by tokens.size - pos

private def parseCommaList {A : Type} (tokens : Array Token) (start : Nat)
    (hStart : start <= tokens.size) (closeKind : TokenKind) (emptyErr : String)
    (elem : (p : Nat) -> start <= p -> p <= tokens.size ->
      Except FunError (Res A tokens p)) :
    Except FunError (Res (List A) tokens start) := do
  if h : start < tokens.size then
    if tokens[start].kind == closeKind then
      .ok (Res.pure [] start hStart)
    else
      let first <- elem start (Nat.le_refl start) hStart
      let rest <- parseCommaListTail tokens start first.next first.hLe
        first.hBnd closeKind (fun p hGt hp => elem p (Nat.le_of_lt hGt) hp)
      .ok {
        val := first.val :: rest.val
        next := rest.next
        hLe := Nat.le_trans first.hLe rest.hLe
        hBnd := rest.hBnd
      }
  else
    .error (FunError.parse (peekAt tokens start).loc emptyErr)

private def isNamedPrefix (tokens : Array Token) (pos : Nat) : Bool :=
  match (peekAt tokens pos).kind with
  | .ident _ => (peekAt tokens (pos + 1)).kind == .colon
  | _        => false

private def parsePat (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) : Except FunError (Adv SPat tokens pos) := do
  if h : pos < tokens.size then
    let tok := tokens[pos]
    match tok.kind with
    | .ident name =>
      .ok { val := .var tok.loc name, next := pos + 1,
            hLt := by omega, hBnd := by omega }
    | .lparen =>
      match consumeKind? tokens (pos + 1) .rparen with
      | some rp =>
        .error (FunError.parse rp.val "empty tuple pattern is not supported")
      | none =>
        let first <- parsePat tokens (pos + 1) (by omega)
        match consumeKind? tokens first.next .comma with
        | none =>
          let rp <- expectKind tokens first.next .rparen "`)`"
          .ok (rp.liftAdv (by have := first.hLt; omega)
            |>.map fun _ => first.val)
        | some pComma =>
          if (peekAt tokens pComma.next).kind == .rparen then
            let msg := "single-element tuple patterns are not supported"
            .error (FunError.parse tok.loc msg)
          else
            let rest <- parseCommaListTail tokens pos first.next
              (by have := first.hLt; omega) first.hBnd .rparen fun p _hGt hp =>
                (parsePat tokens p hp).map Adv.toRes
            let rp <- expectKind tokens rest.next .rparen "`)`"
            .ok (rp.liftAdv (by
                have := first.hLt; have := rest.hLe; omega)
              |>.map fun _ => .tuple tok.loc (first.val :: rest.val))
    | _ =>
      let msg := s!"expected pattern, found {tok.kind.describe}"
      .error (FunError.parse tok.loc msg)
  else
    let msg := "expected pattern, found end of file"
    .error (FunError.parse (peekAt tokens pos).loc msg)
termination_by tokens.size - pos

private inductive ParenTailItem where
  | expr (e : SExpr)
  | item (it : STupleItem)

private def sexprToSType : SExpr -> SType
  | .typeLit _ ty => ty
  | e             => .expr e

private def splitTupleItems : List STupleItem ->
    Prod (List (Prod (Option String) SType)) (List SExpr)
  | [] => ([], [])
  | .field _ b t :: rest =>
    let (fs, ps) := splitTupleItems rest
    ((b, t) :: fs, ps)
  | .whereClause _ p :: rest =>
    let (fs, ps) := splitTupleItems rest
    (fs, p :: ps)

private def buildParenType (loc : Loc) (items : List STupleItem)
    (sawComma : Bool) : Except FunError SType :=
  let (fields, preds) := splitTupleItems items
  match fields with
  | [(b, t)] =>
    if preds.isEmpty then
      if sawComma then
        let msg := "single-element tuple types are not supported"
        .error (FunError.parse loc msg)
      else if b.isSome then
        let msg := "named field requires a tuple or `where` clause"
        .error (FunError.parse loc msg)
      else
        .ok t
    else
      .ok (.refine loc b t preds)
  | _ :: _ :: _ => .ok (.tuple loc items)
  | [] => .error (FunError.parse loc "expected type inside parentheses")

-- Precedence-ranked mutual recursion over `(tokens.size - pos, rank)`,
-- without fuel.
mutual
  private def parseExpr (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Adv SExpr tokens pos) :=
    parsePrec tokens pos hPos .or
  termination_by (tokens.size - pos, 15)
  decreasing_by exact Prod.Lex.right _ (by decide)

  private def parsePrec (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) (lvl : Prec) :
      Except FunError (Adv SExpr tokens pos) := do
    if hU : lvl == .unary then
      parseUnary tokens pos hPos
    else if hC : lvl == .cmp then
      let first <- parsePrec tokens pos hPos .sum
      match consumeMap? tokens first.next cmpOpOfKind with
      | some op =>
        let rhs <- parsePrec tokens op.next op.hBnd .sum
        let nextTok := peekAt tokens rhs.next
        if (cmpOpOfKind nextTok.kind).isSome then
          .error (FunError.parse nextTok.loc
            "comparison operators cannot be chained")
        else
          .ok (rhs.liftAdv (by have := first.hLt; have := op.hLt; omega)
            |>.map (.bin first.val.loc op.val.val first.val))
      | none =>
        .ok first
    else
      let first <- parsePrec tokens pos hPos lvl.next
      let tail <- parseBinTail tokens first.next first.hBnd lvl first.val
      .ok (Adv.lift first.hLt tail)
  termination_by (tokens.size - pos, lvl.rank * 2 + 4)
  decreasing_by
    . apply Prod.Lex.right
      cases lvl <;> simp_all [Prec.rank]
    . apply Prod.Lex.right
      cases lvl <;> simp_all [Prec.rank]
    . apply Prod.Lex.left
      have := first.hLt; have := op.hLt; have := op.hBnd; omega
    . apply Prod.Lex.right
      have hLt := Prec.next_rank_lt hU hC
      omega
    . apply Prod.Lex.left
      have := first.hLt; have := first.hBnd; omega

  private def parseBinTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) (lvl : Prec) (lhs : SExpr) :
      Except FunError (Res SExpr tokens pos) := do
    match consumeMap? tokens pos (binOpForLevel lvl) with
    | some op =>
      let rhs <- parsePrec tokens op.next op.hBnd lvl.next
      let combined := SExpr.bin lhs.loc op.val.val lhs rhs.val
      let rest <- parseBinTail tokens rhs.next rhs.hBnd lvl combined
      .ok (rest.lift (by have := op.hLt; have := rhs.hLt; omega))
    | none =>
      .ok (Res.pure lhs pos hPos)
  termination_by (tokens.size - pos, lvl.rank * 2 + 3)
  decreasing_by
    all_goals apply Prod.Lex.left
    . have := op.hLt; have := op.hBnd; omega
    . have := op.hLt; have := rhs.hLt; have := rhs.hBnd; omega

  private def parseUnary (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Adv SExpr tokens pos) := do
    match consumeKind? tokens pos .bang with
    | some bang =>
      let inner <- parseUnary tokens bang.next bang.hBnd
      .ok (inner.liftAdv (Nat.le_of_lt bang.hLt) |>.map (.not bang.val))
    | none =>
      match consumeKind? tokens pos .minus with
      | some minus =>
        let num? := consumeMap? tokens minus.next fun
          | .intLit n => some n
          | _ => none
        match num? with
        | some num =>
          .ok {
            val := .num minus.val (-(num.val.val : Int))
            next := num.next
            hLt := by have := minus.hLt; have := num.hLt; omega
            hBnd := num.hBnd
          }
        | none =>
          let msg := "unary '-' is only supported on integer literals"
          .error (FunError.parse minus.val msg)
      | none =>
        parsePostfix tokens pos hPos
  termination_by (tokens.size - pos, 3)
  decreasing_by
    . apply Prod.Lex.left
      have := bang.hLt; have := bang.hBnd; omega
    . exact Prod.Lex.right _ (by omega)

  private def parsePostfix (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Adv SExpr tokens pos) := do
    let first <- parseAtom tokens pos hPos
    let tail <- parsePostfixTail tokens first.next first.hBnd first.val
    .ok (Adv.lift first.hLt tail)
  termination_by (tokens.size - pos, 2)
  decreasing_by
    . exact Prod.Lex.right _ (by omega)
    . apply Prod.Lex.left
      have := first.hLt; have := first.hBnd; omega

  private def parsePostfixTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) (target : SExpr) :
      Except FunError (Res SExpr tokens pos) := do
    match consumeKind? tokens pos .dot with
    | none => .ok (Res.pure target pos hPos)
    | some dotTok =>
      if h : dotTok.next < tokens.size then
        let tok := tokens[dotTok.next]
        match tok.kind with
        | .ident method =>
          let pLP <- expectKind tokens (dotTok.next + 1) .lparen "`(`"
          let args <- parseCommaList tokens pLP.next pLP.hBnd .rparen
            "expected argument or `)`" fun p _hLe hp =>
              (parseExpr tokens p hp).map Adv.toRes
          let rp <- expectKind tokens args.next .rparen "`)`"
          let node := SExpr.methodCall dotTok.val target method args.val
          let rest <- parsePostfixTail tokens rp.next rp.hBnd node
          .ok (rest.lift (by
            have := dotTok.hLt; have := pLP.hLt
            have := args.hLe; have := rp.hLt; omega))
        | .intLit idx =>
          let node := SExpr.proj dotTok.val target idx
          let rest <- parsePostfixTail tokens (dotTok.next + 1) (by omega) node
          .ok (rest.lift (by have := dotTok.hLt; omega))
        | _ =>
          let msg :=
            s!"expected method name or tuple index after `.`, " ++
            s!"found {tok.kind.describe}"
          .error (FunError.parse tok.loc msg)
      else
        let loc := (peekAt tokens dotTok.next).loc
        let msg :=
          "expected method name or tuple index after `.`, found end of file"
        .error (FunError.parse loc msg)
  termination_by (tokens.size - pos, 2)
  decreasing_by
    all_goals apply Prod.Lex.left
    . have := dotTok.hLt; have := pLP.hLt; omega
    . have := dotTok.hLt; have := pLP.hLt
      have := args.hLe; have := rp.hLt; have := rp.hBnd; omega
    . have := dotTok.hLt; omega

  private def parseAtom (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Adv SExpr tokens pos) := do
    if h : pos < tokens.size then
      let tok := tokens[pos]
      match tok.kind with
      | .intLit n =>
        .ok { val := .num tok.loc (n : Int), next := pos + 1,
              hLt := by omega, hBnd := by omega }
      | .kwTrue =>
        .ok { val := .boolLit tok.loc true, next := pos + 1,
              hLt := by omega, hBnd := by omega }
      | .kwFalse =>
        .ok { val := .boolLit tok.loc false, next := pos + 1,
              hLt := by omega, hBnd := by omega }
      | .kwIf =>
        parseIf tokens pos hPos
      | .lparen =>
        match consumeKind? tokens (pos + 1) .rparen with
        | some rp =>
          .ok { val := .unitLit tok.loc, next := rp.next,
                hLt := by have := rp.hLt; omega, hBnd := rp.hBnd }
        | none =>
          if (peekAt tokens (pos + 1)).kind == .kwWhere then
            let msg := "expected type or expression before `where`"
            .error (FunError.parse (peekAt tokens (pos + 1)).loc msg)
          else if isNamedPrefix tokens (pos + 1) then
            let tyRes <- parseParenTypeBody tokens tok.loc (pos + 1) (by omega)
            .ok (tyRes.liftAdv (by omega) |>.map (.typeLit tok.loc))
          else
            let first <- parseExpr tokens (pos + 1) (by omega)
            match consumeKind? tokens first.next .comma with
            | none =>
              let rp <- expectKind tokens first.next .rparen "`)`"
              .ok (rp.liftAdv (by have := first.hLt; omega)
                |>.map fun _ => first.val)
            | some pComma =>
              if (peekAt tokens pComma.next).kind == .rparen then
                let msg := "single-element tuples are not supported"
                .error (FunError.parse tok.loc msg)
              else
                let tail <- parseParenTail tokens pComma.next pComma.hBnd
                let rp <- expectKind tokens tail.next .rparen "`)`"
                let hasTypeItem := tail.val.any fun
                  | .item _ => true
                  | .expr _ => false
                if hasTypeItem then
                  let firstItem := STupleItem.field first.val.loc none
                    (sexprToSType first.val)
                  let restItems := tail.val.map fun
                    | .expr e => STupleItem.field e.loc none (sexprToSType e)
                    | .item it => it
                  match buildParenType tok.loc (firstItem :: restItems)
                      true with
                  | .ok ty =>
                    .ok (rp.liftAdv (by
                        have := first.hLt; have := pComma.hLt
                        have := tail.hLe; omega)
                      |>.map fun _ => .typeLit tok.loc ty)
                  | .error err => .error err
                else
                  let restExprs := tail.val.filterMap fun
                    | .expr e => some e
                    | .item _ => none
                  .ok (rp.liftAdv (by
                      have := first.hLt; have := pComma.hLt
                      have := tail.hLe; omega)
                    |>.map fun _ => .tupleLit tok.loc (first.val :: restExprs))
      | .ident name =>
        match consumeKind? tokens (pos + 1) .lparen with
        | some lp =>
          let args <- parseCommaList tokens lp.next lp.hBnd .rparen
            "expected argument or `)`" fun p _hLe hp =>
              (parseExpr tokens p hp).map Adv.toRes
          let rp <- expectKind tokens args.next .rparen "`)`"
          .ok (rp.liftAdv (by have := lp.hLt; have := args.hLe; omega)
            |>.map fun _ => .call tok.loc name args.val)
        | none =>
          .ok { val := .var tok.loc name, next := pos + 1,
                hLt := by omega, hBnd := by omega }
      | _ =>
        let msg := s!"expected expression, found {tok.kind.describe}"
        .error (FunError.parse tok.loc msg)
    else
      let msg := "expected expression, found end of file"
      .error (FunError.parse (peekAt tokens pos).loc msg)
  termination_by (tokens.size - pos, 1)
  decreasing_by
    . exact Prod.Lex.right _ (by omega)
    . apply Prod.Lex.left; omega
    . apply Prod.Lex.left; omega
    . apply Prod.Lex.left
      have := first.hLt; have := pComma.hLt; have := pComma.hBnd; omega
    . apply Prod.Lex.left; have := lp.hLt; omega

  private def parseIf (tokens : Array Token) (pos : Nat)
      (_hPos : pos <= tokens.size) :
      Except FunError (Adv SExpr tokens pos) := do
    let ifTok <- expectKind tokens pos .kwIf "`if`"
    let cond <- parseExpr tokens ifTok.next ifTok.hBnd
    let thenBranch <- parseBlock tokens cond.next cond.hBnd
    let pElse <- expectKind tokens thenBranch.next .kwElse "`else`"
    let elseBranch <-
      if (peekAt tokens pElse.next).kind == .kwIf then
        parseIf tokens pElse.next pElse.hBnd
      else
        parseBlock tokens pElse.next pElse.hBnd
    .ok (elseBranch.liftAdv (by
        have := ifTok.hLt; have := cond.hLt
        have := thenBranch.hLt; have := pElse.hLt; omega)
      |>.map (.ifExpr ifTok.val cond.val thenBranch.val))
  termination_by (tokens.size - pos, 0)
  decreasing_by
    all_goals apply Prod.Lex.left
    . have := ifTok.hLt; have := ifTok.hBnd; omega
    . have := ifTok.hLt; have := cond.hLt; have := cond.hBnd; omega
    . have := ifTok.hLt; have := cond.hLt
      have := thenBranch.hLt; have := pElse.hLt; have := pElse.hBnd; omega
    . have := ifTok.hLt; have := cond.hLt
      have := thenBranch.hLt; have := pElse.hLt; have := pElse.hBnd; omega

  private def parseType (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) : Except FunError (Adv SType tokens pos) := do
    match consumeKind? tokens pos .lparen with
    | some lp =>
      let res <- parseParenTypeBody tokens lp.val lp.next lp.hBnd
      .ok (res.liftAdv (Nat.le_of_lt lp.hLt))
    | none =>
      let e <- parseExpr tokens pos hPos
      .ok (e.map sexprToSType)
  termination_by (tokens.size - pos, 16)
  decreasing_by
    . apply Prod.Lex.left; have := lp.hLt; have := lp.hBnd; omega
    . exact Prod.Lex.right _ (by omega)

  private def parseParenTypeBody (tokens : Array Token) (lpLoc : Loc)
      (pos : Nat) (hPos : pos <= tokens.size) :
      Except FunError (Adv SType tokens pos) := do
    match consumeKind? tokens pos .rparen with
    | some rp =>
      .ok (rp.map fun _ => .expr (.unitLit lpLoc))
    | none =>
      if (peekAt tokens pos).kind == .kwWhere then
        let msg := "expected type before `where`"
        .error (FunError.parse (peekAt tokens pos).loc msg)
      else
        let firstRes : Except FunError (Adv STupleItem tokens pos) :=
          if isNamedPrefix tokens pos then do
            let nameTok <- expectIdent tokens pos "binder name"
            let pColon <- expectKind tokens nameTok.next .colon "`:`"
            let ty <- parseType tokens pColon.next pColon.hBnd
            .ok (ty.liftAdv (by
                have := nameTok.hLt; have := pColon.hLt; omega)
              |>.map fun t => .field nameTok.val.loc (some nameTok.val.val) t)
          else do
            let ty <- parseType tokens pos hPos
            .ok (ty.map fun t => .field t.loc none t)
        let first <- firstRes
        match consumeKind? tokens first.next .comma with
        | none =>
          let rp <- expectKind tokens first.next .rparen "`)`"
          match buildParenType lpLoc [first.val] false with
          | .ok ty =>
            .ok (rp.liftAdv (by have := first.hLt; omega) |>.map fun _ => ty)
          | .error err => .error err
        | some pComma =>
          if (peekAt tokens pComma.next).kind == .rparen then
            let msg := "single-element tuple types are not supported"
            .error (FunError.parse lpLoc msg)
          else
            let tail <- parseTupleTypeTail tokens pComma.next pComma.hBnd
            let rp <- expectKind tokens tail.next .rparen "`)`"
            match buildParenType lpLoc (first.val :: tail.val) true with
            | .ok ty =>
              .ok (rp.liftAdv (by
                  have := first.hLt; have := pComma.hLt
                  have := tail.hLe; omega)
                |>.map fun _ => ty)
            | .error err => .error err
  termination_by (tokens.size - pos, 17)
  decreasing_by
    . apply Prod.Lex.left
      have := nameTok.hLt; have := pColon.hLt; have := pColon.hBnd; omega
    . exact Prod.Lex.right _ (by omega)
    . apply Prod.Lex.left
      have := first.hLt; have := pComma.hLt; have := pComma.hBnd; omega

  private def parseTupleTypeTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) :
      Except FunError (Res (List STupleItem) tokens pos) := do
    if (peekAt tokens pos).kind == .rparen then
      .ok (Res.pure [] pos hPos)
    else
      match consumeKind? tokens pos .kwWhere with
      | some kw =>
        let pred <- parseExpr tokens kw.next kw.hBnd
        let item := STupleItem.whereClause kw.val pred.val
        match consumeKind? tokens pred.next .comma with
        | none =>
          .ok { val := [item], next := pred.next,
                hLe := by have := kw.hLt; have := pred.hLt; omega,
                hBnd := pred.hBnd }
        | some pComma =>
          let rest <- parseTupleTypeTail tokens pComma.next pComma.hBnd
          .ok (rest.lift (by
              have := kw.hLt; have := pred.hLt; have := pComma.hLt; omega)
            |>.map fun xs => item :: xs)
      | none =>
        if isNamedPrefix tokens pos then
          let nameTok <- expectIdent tokens pos "binder name"
          let pColon <- expectKind tokens nameTok.next .colon "`:`"
          let ty <- parseType tokens pColon.next pColon.hBnd
          let item := STupleItem.field nameTok.val.loc
            (some nameTok.val.val) ty.val
          match consumeKind? tokens ty.next .comma with
          | none =>
            .ok { val := [item], next := ty.next,
                  hLe := by
                    have := nameTok.hLt; have := pColon.hLt
                    have := ty.hLt; omega,
                  hBnd := ty.hBnd }
          | some pComma =>
            let rest <- parseTupleTypeTail tokens pComma.next pComma.hBnd
            .ok (rest.lift (by
                have := nameTok.hLt; have := pColon.hLt
                have := ty.hLt; have := pComma.hLt; omega)
              |>.map fun xs => item :: xs)
        else
          let ty <- parseType tokens pos hPos
          let item := STupleItem.field ty.val.loc none ty.val
          match consumeKind? tokens ty.next .comma with
          | none =>
            .ok { val := [item], next := ty.next,
                  hLe := Nat.le_of_lt ty.hLt, hBnd := ty.hBnd }
          | some pComma =>
            let rest <- parseTupleTypeTail tokens pComma.next pComma.hBnd
            .ok (rest.lift (by have := ty.hLt; have := pComma.hLt; omega)
              |>.map fun xs => item :: xs)
  termination_by (tokens.size - pos, 18)
  decreasing_by
    . apply Prod.Lex.left; have := kw.hLt; have := kw.hBnd; omega
    . apply Prod.Lex.left
      have := kw.hLt; have := pred.hLt; have := pComma.hLt
      have := pComma.hBnd; omega
    . apply Prod.Lex.left
      have := nameTok.hLt; have := pColon.hLt; have := pColon.hBnd; omega
    . apply Prod.Lex.left
      have := nameTok.hLt; have := pColon.hLt
      have := ty.hLt; have := pComma.hLt; have := pComma.hBnd; omega
    . exact Prod.Lex.right _ (by omega)
    . apply Prod.Lex.left
      have := ty.hLt; have := pComma.hLt; have := pComma.hBnd; omega

  private def parseParenTail (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) :
      Except FunError (Res (List ParenTailItem) tokens pos) := do
    if (peekAt tokens pos).kind == .rparen then
      .ok (Res.pure [] pos hPos)
    else
      match consumeKind? tokens pos .kwWhere with
      | some kw =>
        let pred <- parseExpr tokens kw.next kw.hBnd
        let item := ParenTailItem.item (.whereClause kw.val pred.val)
        match consumeKind? tokens pred.next .comma with
        | none =>
          .ok { val := [item], next := pred.next,
                hLe := by have := kw.hLt; have := pred.hLt; omega,
                hBnd := pred.hBnd }
        | some pComma =>
          let rest <- parseParenTail tokens pComma.next pComma.hBnd
          .ok (rest.lift (by
              have := kw.hLt; have := pred.hLt; have := pComma.hLt; omega)
            |>.map fun xs => item :: xs)
      | none =>
        if isNamedPrefix tokens pos then
          let nameTok <- expectIdent tokens pos "binder name"
          let pColon <- expectKind tokens nameTok.next .colon "`:`"
          let ty <- parseType tokens pColon.next pColon.hBnd
          let item := ParenTailItem.item
            (.field nameTok.val.loc (some nameTok.val.val) ty.val)
          match consumeKind? tokens ty.next .comma with
          | none =>
            .ok { val := [item], next := ty.next,
                  hLe := by
                    have := nameTok.hLt; have := pColon.hLt
                    have := ty.hLt; omega,
                  hBnd := ty.hBnd }
          | some pComma =>
            let rest <- parseParenTail tokens pComma.next pComma.hBnd
            .ok (rest.lift (by
                have := nameTok.hLt; have := pColon.hLt
                have := ty.hLt; have := pComma.hLt; omega)
              |>.map fun xs => item :: xs)
        else
          let e <- parseExpr tokens pos hPos
          let item := ParenTailItem.expr e.val
          match consumeKind? tokens e.next .comma with
          | none =>
            .ok { val := [item], next := e.next,
                  hLe := Nat.le_of_lt e.hLt, hBnd := e.hBnd }
          | some pComma =>
            let rest <- parseParenTail tokens pComma.next pComma.hBnd
            .ok (rest.lift (by have := e.hLt; have := pComma.hLt; omega)
              |>.map fun xs => item :: xs)
  termination_by (tokens.size - pos, 19)
  decreasing_by
    . apply Prod.Lex.left; have := kw.hLt; have := kw.hBnd; omega
    . apply Prod.Lex.left
      have := kw.hLt; have := pred.hLt; have := pComma.hLt
      have := pComma.hBnd; omega
    . apply Prod.Lex.left
      have := nameTok.hLt; have := pColon.hLt; have := pColon.hBnd; omega
    . apply Prod.Lex.left
      have := nameTok.hLt; have := pColon.hLt
      have := ty.hLt; have := pComma.hLt; have := pComma.hBnd; omega
    . exact Prod.Lex.right _ (by omega)
    . apply Prod.Lex.left
      have := e.hLt; have := pComma.hLt; have := pComma.hBnd; omega

  private def parseBlockBody (tokens : Array Token) (pos : Nat)
      (hPos : pos <= tokens.size) :
      Except FunError (Adv SExpr tokens pos) := do
    match consumeKind? tokens pos .kwLet with
    | some kw =>
      let pat <- parsePat tokens kw.next kw.hBnd
      match consumeKind? tokens pat.next .colon with
      | some pColon =>
        let ty <- parseType tokens pColon.next pColon.hBnd
        let pEq <- expectKind tokens ty.next .eq "`=`"
        let val <- parseExpr tokens pEq.next pEq.hBnd
        let pSemi <- expectKind tokens val.next .semi "`;`"
        let body <- parseBlockBody tokens pSemi.next pSemi.hBnd
        .ok (body.liftAdv (by
            have := kw.hLt; have := pat.hLt; have := pColon.hLt
            have := ty.hLt; have := pEq.hLt; have := val.hLt
            have := pSemi.hLt; omega)
          |>.map (.letIn kw.val pat.val (some ty.val) val.val))
      | none =>
        let pEq <- expectKind tokens pat.next .eq "`=`"
        let val <- parseExpr tokens pEq.next pEq.hBnd
        let pSemi <- expectKind tokens val.next .semi "`;`"
        let body <- parseBlockBody tokens pSemi.next pSemi.hBnd
        .ok (body.liftAdv (by
            have := kw.hLt; have := pat.hLt
            have := pEq.hLt; have := val.hLt; have := pSemi.hLt; omega)
          |>.map (.letIn kw.val pat.val none val.val))
    | none =>
      if h : pos < tokens.size then
        let first <- parseExpr tokens pos hPos
        match consumeKind? tokens first.next .semi with
        | some pSemi =>
          let rest <- parseBlockBody tokens pSemi.next pSemi.hBnd
          .ok (rest.liftAdv (by
              have := first.hLt; have := pSemi.hLt; omega)
            |>.map (.seq first.val.loc first.val))
        | none => .ok first
      else
        let msg := "expected block body expression"
        .error (FunError.parse (peekAt tokens pos).loc msg)
  termination_by (tokens.size - pos, 20)
  decreasing_by
    . apply Prod.Lex.left
      have := kw.hLt; have := pat.hLt
      have := pColon.hLt; have := pColon.hBnd; omega
    . apply Prod.Lex.left
      have := kw.hLt; have := pat.hLt; have := pColon.hLt
      have := ty.hLt; have := pEq.hLt; have := pEq.hBnd; omega
    . apply Prod.Lex.left
      have := kw.hLt; have := pat.hLt; have := pColon.hLt
      have := ty.hLt; have := pEq.hLt; have := val.hLt
      have := pSemi.hLt; have := pSemi.hBnd; omega
    . apply Prod.Lex.left
      have := kw.hLt; have := pat.hLt; have := pEq.hLt
      have := pEq.hBnd; omega
    . apply Prod.Lex.left
      have := kw.hLt; have := pat.hLt; have := pEq.hLt
      have := val.hLt; have := pSemi.hLt; have := pSemi.hBnd; omega
    . exact Prod.Lex.right _ (by omega)
    . apply Prod.Lex.left
      have := first.hLt; have := pSemi.hLt; have := pSemi.hBnd; omega

  private def parseBlock (tokens : Array Token) (pos : Nat)
      (_hPos : pos <= tokens.size) :
      Except FunError (Adv SExpr tokens pos) := do
    let pOpen <- expectKind tokens pos .lbrace "`{`"
    let body <- parseBlockBody tokens pOpen.next pOpen.hBnd
    let pClose <- expectKind tokens body.next .rbrace "`}`"
    .ok (pClose.liftAdv (by have := pOpen.hLt; have := body.hLt; omega)
      |>.map fun _ => body.val)
  termination_by (tokens.size - pos, 21)
  decreasing_by
    apply Prod.Lex.left
    have := pOpen.hLt; have := pOpen.hBnd; omega
end

private def parseParam (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) : Except FunError (Adv SParam tokens pos) := do
  match consumeKind? tokens pos .kwWhere with
  | some kw =>
    let pred <- parseExpr tokens kw.next kw.hBnd
    .ok (pred.liftAdv (Nat.le_of_lt kw.hLt) |>.map fun predExpr =>
      .contract kw.val predExpr)
  | none =>
    let modRes : Res (Option Loc) tokens pos :=
      match consumeKind? tokens pos .kwComptime with
      | some m => m.toRes.map some
      | none   => Res.pure none pos hPos
    let nameTok <- expectIdent tokens modRes.next "parameter name"
    let (paramLoc, isComptime) := match modRes.val with
      | some loc => (loc, true)
      | none     => (nameTok.val.loc, false)
    let pColon <- expectKind tokens nameTok.next .colon "`:`"
    let ty <- parseType tokens pColon.next pColon.hBnd
    .ok (ty.liftAdv (by
        have := modRes.hLe; have := nameTok.hLt; have := pColon.hLt; omega)
      |>.map fun tyExpr =>
        .typed paramLoc isComptime nameTok.val.val tyExpr)

private def parseAttrItem (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) : Except FunError (Adv SAttr tokens pos) := do
  let nameTok <- expectIdent tokens pos "attribute name"
  match consumeKind? tokens nameTok.next .lparen with
  | some lp =>
    let args <- parseCommaList tokens lp.next lp.hBnd .rparen
      "expected argument or `)`" fun p _hLe hp =>
        (parseExpr tokens p hp).map Adv.toRes
    let rp <- expectKind tokens args.next .rparen "`)`"
    .ok (rp.liftAdv (by
        have := nameTok.hLt; have := lp.hLt; have := args.hLe; omega)
      |>.map fun _ =>
        { loc := nameTok.val.loc, name := nameTok.val.val,
          args := some args.val })
  | none =>
    .ok (nameTok.map fun tv => { loc := tv.loc, name := tv.val, args := none })

private def parseAttrGroup (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) :
    Except FunError (Adv (List SAttr) tokens pos) := do
  let pHash <- expectKind tokens pos .hash "`#`"
  let pLB <- expectKind tokens pHash.next .lbracket "`[`"
  let first <- parseAttrItem tokens pLB.next pLB.hBnd
  let rest <- parseCommaListTail tokens pLB.next first.next
    (Nat.le_of_lt first.hLt) first.hBnd .rbracket fun p _hGt hp =>
      (parseAttrItem tokens p hp).map Adv.toRes
  let pRB <- expectKind tokens rest.next .rbracket "`]`"
  let nextTok := peekAt tokens pRB.next
  if nextTok.kind != .eof && nextTok.loc.line == pRB.val.line then
    let msg := "attribute must be followed by a newline"
    .error (FunError.parse nextTok.loc msg)
  else
    .ok (pRB.liftAdv (by
        have := pHash.hLt; have := pLB.hLt; have := first.hLt
        have := rest.hLe; omega)
      |>.map fun _ => first.val :: rest.val)

private def parseAttrs (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) :
    Except FunError (Res (List SAttr) tokens pos) := do
  if (peekAt tokens pos).kind == .hash then
    let grp <- parseAttrGroup tokens pos hPos
    have _hTerm : tokens.size - grp.next < tokens.size - pos := by
      have := grp.hLt; have := grp.hBnd; omega
    let rest <- parseAttrs tokens grp.next grp.hBnd
    .ok (rest.lift (Nat.le_of_lt grp.hLt) |>.map fun xs => grp.val ++ xs)
  else
    .ok (Res.pure [] pos hPos)
termination_by tokens.size - pos

private def parseFunctionAfterAttrs (tokens : Array Token) (attrLoc : Loc)
    (attrs : List SAttr) (pos : Nat) (_hPos : pos <= tokens.size) :
    Except FunError (Adv SFunc tokens pos) := do
  let fTok <- expectKind tokens pos .kwFun "`fun`"
  let loc := if attrs.isEmpty then fTok.val else attrLoc
  let nameTok <- expectIdent tokens fTok.next "function name"
  let pLP <- expectKind tokens nameTok.next .lparen "`(`"
  let params <- parseCommaList tokens pLP.next pLP.hBnd .rparen
    "expected parameter or `)`" fun p _hLe hp =>
      (parseParam tokens p hp).map Adv.toRes
  let pRP <- expectKind tokens params.next .rparen "`)`"
  let pArrow <- expectKind tokens pRP.next .arrow "`->`"
  let retTy <- parseType tokens pArrow.next pArrow.hBnd
  let body <- parseBlock tokens retTy.next retTy.hBnd
  .ok (body.liftAdv (by
      have := fTok.hLt; have := nameTok.hLt
      have := pLP.hLt; have := params.hLe; have := pRP.hLt
      have := pArrow.hLt; have := retTy.hLt; omega)
    |>.map fun bodyExpr =>
      { loc, attrs, name := nameTok.val.val,
        params := params.val, retTy := retTy.val, body := bodyExpr })

private def parseTypeAlias (tokens : Array Token) (pos : Nat)
    (_hPos : pos <= tokens.size) :
    Except FunError (Adv STypeAlias tokens pos) := do
  let tTok <- expectKind tokens pos .kwType "`type`"
  let nameTok <- expectIdent tokens tTok.next "type name"
  let paramsRes <-
    match consumeKind? tokens nameTok.next .lparen with
    | some lp => do
      let ps <- parseCommaList tokens lp.next lp.hBnd .rparen
        "expected parameter or `)`" fun p _hLe hp =>
          (parseParam tokens p hp).map Adv.toRes
      let rp <- expectKind tokens ps.next .rparen "`)`"
      .ok { val := ps.val, next := rp.next,
            hLe := by have := lp.hLt; have := ps.hLe; have := rp.hLt; omega,
            hBnd := rp.hBnd : Res (List SParam) tokens nameTok.next }
    | none =>
      .ok (Res.pure [] nameTok.next nameTok.hBnd)
  let pEq <- expectKind tokens paramsRes.next .eq "`=`"
  let body <- parseType tokens pEq.next pEq.hBnd
  .ok (body.liftAdv (by
      have := tTok.hLt; have := nameTok.hLt; have := paramsRes.hLe
      have := pEq.hLt; omega)
    |>.map fun bodyTy =>
      { loc := tTok.val, name := nameTok.val.val,
        params := paramsRes.val, body := bodyTy })

private def parseDecl (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) : Except FunError (Adv SDecl tokens pos) := do
  let attrs <- parseAttrs tokens pos hPos
  let attrLoc := (peekAt tokens pos).loc
  let tok := peekAt tokens attrs.next
  match tok.kind with
  | .kwType =>
    if !attrs.val.isEmpty then
      let msg := "attributes are not supported on `type` declarations"
      .error (FunError.parse attrLoc msg)
    else
      let ta <- parseTypeAlias tokens attrs.next attrs.hBnd
      .ok (ta.liftAdv attrs.hLe |>.map .typeAlias)
  | .kwFun =>
    let fn <- parseFunctionAfterAttrs tokens attrLoc attrs.val
      attrs.next attrs.hBnd
    .ok (fn.liftAdv attrs.hLe |>.map .func)
  | _ =>
    let msg :=
      if attrs.val.isEmpty then
        s!"expected `fun`, `type`, `#`, or end of file, " ++
        s!"found {tok.kind.describe}"
      else
        s!"expected `fun` after attributes, found {tok.kind.describe}"
    .error (FunError.parse tok.loc msg)

private def parseDeclsTail (tokens : Array Token) (pos : Nat)
    (hPos : pos <= tokens.size) : Except FunError (List SDecl) := do
  let tok := peekAt tokens pos
  match tok.kind with
  | .eof => .ok []
  | .kwFun | .kwType | .hash =>
    let d <- parseDecl tokens pos hPos
    have _hTerm : tokens.size - d.next < tokens.size - pos := by
      have := d.hLt; have := d.hBnd; omega
    let rest <- parseDeclsTail tokens d.next d.hBnd
    .ok (d.val :: rest)
  | _ =>
    let msg :=
      s!"expected `fun`, `type`, `#`, or end of file, found {tok.kind.describe}"
    .error (FunError.parse tok.loc msg)
termination_by tokens.size - pos

end Parser

public def parseTokens (tokens : Array Token) : Except FunError SProgram := do
  let tok := Parser.peekAt tokens 0
  if tok.kind == .eof then
    .error (FunError.parse tok.loc "expected at least one function definition")
  else
    let first <- Parser.parseDecl tokens 0 (Nat.zero_le _)
    let rest <- Parser.parseDeclsTail tokens first.next first.hBnd
    .ok { decls := first.val :: rest }

public def parseSource (src : String) : Except FunError SProgram := do
  let tokens <- tokenize src
  parseTokens tokens

end Fun.Syntax
