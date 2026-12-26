module

public import Fun.Common.Error

namespace Fun.Syntax

open Fun.Common

public inductive TokenKind where
  | kwFun
  | kwType
  | kwLet
  | kwTrue
  | kwFalse
  | kwIf
  | kwElse
  | kwComptime
  | kwWhere
  | ident (name : String)
  | intLit (value : Nat)
  | lparen
  | rparen
  | lbrace
  | rbrace
  | lbracket
  | rbracket
  | hash
  | colon
  | comma
  | semi
  | dot
  | eq
  | eqeq
  | bangEq
  | bang
  | lt
  | le
  | gt
  | ge
  | andAnd
  | orOr
  | arrow
  | plus
  | minus
  | star
  | slash
  | percent
  | eof
  deriving Repr, BEq, DecidableEq

namespace TokenKind

public def describe : TokenKind -> String
  | .kwFun      => "`fun`"
  | .kwType     => "`type`"
  | .kwLet      => "`let`"
  | .kwTrue     => "`true`"
  | .kwFalse    => "`false`"
  | .kwIf       => "`if`"
  | .kwElse     => "`else`"
  | .kwComptime => "`comptime`"
  | .kwWhere    => "`where`"
  | .ident s    => s!"identifier `{s}`"
  | .intLit n   => s!"integer `{n}`"
  | .lparen     => "`(`"
  | .rparen     => "`)`"
  | .lbrace     => "`{`"
  | .rbrace     => "`}`"
  | .lbracket   => "`[`"
  | .rbracket   => "`]`"
  | .hash       => "`#`"
  | .colon      => "`:`"
  | .comma      => "`,`"
  | .semi       => "`;`"
  | .dot        => "`.`"
  | .eq         => "`=`"
  | .eqeq       => "`==`"
  | .bangEq     => "`!=`"
  | .bang       => "`!`"
  | .lt         => "`<`"
  | .le         => "`<=`"
  | .gt         => "`>`"
  | .ge         => "`>=`"
  | .andAnd     => "`&&`"
  | .orOr       => "`||`"
  | .arrow      => "`->`"
  | .plus       => "`+`"
  | .minus      => "`-`"
  | .star       => "`*`"
  | .slash      => "`/`"
  | .percent    => "`%`"
  | .eof        => "end of file"

end TokenKind

public structure Token where
  kind : TokenKind
  loc  : Loc
  deriving Repr, BEq, DecidableEq

namespace Lexer

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def isDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def isIdentStart (c : Char) : Bool :=
  ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_'

private def isIdentCont (c : Char) : Bool :=
  isIdentStart c || isDigit c

private def advanceChar (c : Char) (loc : Loc) : Loc :=
  if c == '\n' then
    { offset := loc.offset + 1, line := loc.line + 1, col := 1 }
  else
    { offset := loc.offset + 1, line := loc.line, col := loc.col + 1 }

private structure Scan (A : Type) (start : Nat) where
  val : A
  idx : Nat
  loc : Loc
  hLe : start <= idx

private def skipLineComment (chars : Array Char) (start : Nat) (idx : Nat)
    (hStart : start <= idx) (loc : Loc) : Scan Unit start :=
  if h : idx < chars.size then
    let c := chars[idx]
    let loc' := advanceChar c loc
    if c == '\n' then
      { val := (), idx := idx + 1, loc := loc', hLe := by omega }
    else
      skipLineComment chars start (idx + 1) (by omega) loc'
  else
    { val := (), idx, loc, hLe := hStart }
termination_by chars.size - idx

private def skipWsAndComments (chars : Array Char) (start : Nat) (idx : Nat)
    (hStart : start <= idx) (loc : Loc) : Scan Unit start :=
  if h : idx < chars.size then
    let c := chars[idx]
    if isSpace c then
      skipWsAndComments chars start (idx + 1) (by omega) (advanceChar c loc)
    else if hSlash : c == '/' && idx + 1 < chars.size then
      if chars[idx + 1]'(by simp_all) == '/' then
        let { idx := idx1, loc := loc1, hLe := h1, .. } :=
          skipLineComment chars (idx + 2) (idx + 2) (Nat.le_refl _)
            (advanceChar '/' (advanceChar '/' loc))
        skipWsAndComments chars start idx1 (by omega) loc1
      else
        { val := (), idx, loc, hLe := hStart }
    else
      { val := (), idx, loc, hLe := hStart }
  else
    { val := (), idx, loc, hLe := hStart }
termination_by chars.size - idx

private def scanWhile {A : Type} (chars : Array Char) (start : Nat) (idx : Nat)
    (hStart : start <= idx) (loc : Loc) (pred : Char -> Bool)
    (step : A -> Char -> A) (acc : A) : Scan A start :=
  if h : idx < chars.size then
    let c := chars[idx]
    if pred c then
      scanWhile chars start (idx + 1) (by omega) (advanceChar c loc)
        pred step (step acc c)
    else
      { val := acc, idx, loc, hLe := hStart }
  else
    { val := acc, idx, loc, hLe := hStart }
termination_by chars.size - idx

private def keywordOrIdent (s : String) : TokenKind :=
  match s with
  | "fun"      => .kwFun
  | "type"     => .kwType
  | "let"      => .kwLet
  | "true"     => .kwTrue
  | "false"    => .kwFalse
  | "if"       => .kwIf
  | "else"     => .kwElse
  | "comptime" => .kwComptime
  | "where"    => .kwWhere
  | _          => .ident s

private def singleCharKind? : Char -> Option TokenKind
  | '(' => some .lparen
  | ')' => some .rparen
  | '{' => some .lbrace
  | '}' => some .rbrace
  | '[' => some .lbracket
  | ']' => some .rbracket
  | '#' => some .hash
  | ',' => some .comma
  | ';' => some .semi
  | '+' => some .plus
  | '*' => some .star
  | '/' => some .slash
  | '%' => some .percent
  | ':' => some .colon
  | '.' => some .dot
  | _   => none

private def twoCharOp (chars : Array Char) (idx : Nat) (loc nextLoc : Loc)
    (c1 c2 : Char) (k2 : TokenKind) (k1? : Option TokenKind) :
    Except FunError (Scan Token (idx + 1)) :=
  let next? := if h2 : idx + 1 < chars.size then some chars[idx + 1] else none
  if next? == some c2 then
    .ok { val := { kind := k2, loc }, idx := idx + 2,
          loc := advanceChar c2 nextLoc, hLe := by omega }
  else
    match k1?, next? with
    | some k1, _ =>
      .ok { val := { kind := k1, loc }, idx := idx + 1,
            loc := nextLoc, hLe := Nat.le_refl _ }
    | none, some _ =>
      .error (FunError.lex loc
        s!"unexpected character `{c1}` (expected `{c1}{c2}`)")
    | none, none =>
      .error (FunError.lex loc
        s!"unexpected character `{c1}` at end of input")

private def lexSymbol (chars : Array Char) (idx : Nat) (loc : Loc)
    (c : Char) : Except FunError (Scan Token (idx + 1)) :=
  let nextLoc := advanceChar c loc
  match singleCharKind? c with
  | some kind =>
    .ok { val := { kind, loc }, idx := idx + 1,
          loc := nextLoc, hLe := Nat.le_refl _ }
  | none =>
    let op := fun c2 k2 k1? => twoCharOp chars idx loc nextLoc c c2 k2 k1?
    match c with
    | '=' => op '=' .eqeq   (some .eq)
    | '!' => op '=' .bangEq (some .bang)
    | '<' => op '=' .le     (some .lt)
    | '>' => op '=' .ge     (some .gt)
    | '&' => op '&' .andAnd none
    | '|' => op '|' .orOr   none
    | '-' => op '>' .arrow  (some .minus)
    | _   => .error (FunError.lex loc s!"unexpected character `{c}`")

private def lexLoop (chars : Array Char) (idx0 : Nat) (loc0 : Loc)
    (acc : Array Token) : Except FunError (Array Token) := do
  let { idx, loc, hLe := hWs, .. } :=
    skipWsAndComments chars idx0 idx0 (Nat.le_refl _) loc0
  if h : idx < chars.size then
    let c := chars[idx]
    if isDigit c then
      let initVal := c.toNat - '0'.toNat
      let { val, idx := idx', loc := loc', hLe := hAdv } :=
        scanWhile chars (idx + 1) (idx + 1) (Nat.le_refl _) (advanceChar c loc)
          isDigit (fun n ch => n * 10 + (ch.toNat - '0'.toNat)) initVal
      lexLoop chars idx' loc' (acc.push { kind := .intLit val, loc })
    else if isIdentStart c then
      let { val := name, idx := idx', loc := loc', hLe := hAdv } :=
        scanWhile chars (idx + 1) (idx + 1) (Nat.le_refl _) (advanceChar c loc)
          isIdentCont String.push (String.singleton c)
      let kind := keywordOrIdent name
      lexLoop chars idx' loc' (acc.push { kind, loc })
    else
      let { val := tok, idx := idx', loc := loc', hLe := hAdv } <-
        lexSymbol chars idx loc c
      lexLoop chars idx' loc' (acc.push tok)
  else
    .ok (acc.push { kind := .eof, loc })
termination_by chars.size - idx0
decreasing_by all_goals omega

end Lexer

/-- Reserves keywords (`fun`/`type`/`let`/`true`/`false`/`if`/`else`/
    `comptime`/`where`) and always appends a trailing `.eof` sentinel token. -/
public def tokenize (src : String) : Except FunError (Array Token) :=
  let chars := src.toList.toArray
  Lexer.lexLoop chars 0 Loc.start #[]

end Fun.Syntax
