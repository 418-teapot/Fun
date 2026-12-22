module

public import Fun.Common.Error

namespace Fun.Syntax

open Fun.Common

public inductive TokenKind where
  | kwFun
  | kwLet
  | kwTrue
  | kwFalse
  | kwIf
  | kwElse
  | kwComptime
  | kwUsing
  | kwExpose
  | ident (name : String)
  | intLit (value : Nat)
  | lparen
  | rparen
  | lbrace
  | rbrace
  | colon
  | comma
  | semi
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
  | slash
  | eof
  deriving Repr, BEq, DecidableEq

namespace TokenKind

public def describe : TokenKind -> String
  | .kwFun      => "`fun`"
  | .kwLet      => "`let`"
  | .kwTrue     => "`true`"
  | .kwFalse    => "`false`"
  | .kwIf       => "`if`"
  | .kwElse     => "`else`"
  | .kwComptime => "`comptime`"
  | .kwUsing    => "`using`"
  | .kwExpose   => "`expose`"
  | .ident s    => s!"identifier `{s}`"
  | .intLit n   => s!"integer `{n}`"
  | .lparen     => "`(`"
  | .rparen     => "`)`"
  | .lbrace     => "`{`"
  | .rbrace     => "`}`"
  | .colon      => "`:`"
  | .comma      => "`,`"
  | .semi       => "`;`"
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
  | .slash      => "`/`"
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

private def skipLineComment (chars : Array Char) (idx : Nat) (loc : Loc) :
    Prod Nat Loc :=
  if h : idx < chars.size then
    let c := chars[idx]
    let loc' := advanceChar c loc
    if c == '\n' then
      (idx + 1, loc')
    else
      skipLineComment chars (idx + 1) loc'
  else
    (idx, loc)
termination_by chars.size - idx

private theorem skipLineComment_ge (chars : Array Char) (idx : Nat)
    (loc : Loc) : idx <= (skipLineComment chars idx loc).1 := by
  unfold skipLineComment
  split
  . dsimp only
    split
    . simp
    . have ih := skipLineComment_ge chars (idx + 1) (advanceChar chars[idx] loc)
      omega
  . exact Nat.le_refl idx
termination_by chars.size - idx

private def skipWsAndComments (chars : Array Char) (idx : Nat) (loc : Loc) :
    Prod Nat Loc :=
  if h : idx < chars.size then
    let c := chars[idx]
    if isSpace c then
      skipWsAndComments chars (idx + 1) (advanceChar c loc)
    else if hSlash : c == '/' && idx + 1 < chars.size then
      if chars[idx + 1]'(by simp_all) == '/' then
        have hGe := skipLineComment_ge chars (idx + 2)
          (advanceChar '/' (advanceChar '/' loc))
        let c1 := skipLineComment chars (idx + 2)
          (advanceChar '/' (advanceChar '/' loc))
        skipWsAndComments chars c1.1 c1.2
      else
        (idx, loc)
    else
      (idx, loc)
  else
    (idx, loc)
termination_by chars.size - idx

private theorem skipWsAndComments_ge (chars : Array Char) (idx : Nat)
    (loc : Loc) : idx <= (skipWsAndComments chars idx loc).1 := by
  unfold skipWsAndComments
  split
  . dsimp only
    split
    . have ih :=
        skipWsAndComments_ge chars (idx + 1) (advanceChar chars[idx] loc)
      omega
    . split
      . split
        . have hc1 := skipLineComment_ge chars (idx + 2)
            (advanceChar '/' (advanceChar '/' loc))
          have ih := skipWsAndComments_ge chars
            (skipLineComment chars (idx + 2)
              (advanceChar '/' (advanceChar '/' loc))).1
            (skipLineComment chars (idx + 2)
              (advanceChar '/' (advanceChar '/' loc))).2
          omega
        . exact Nat.le_refl idx
      . exact Nat.le_refl idx
  . exact Nat.le_refl idx
termination_by chars.size - idx

private def readDigits (chars : Array Char) (idx : Nat) (loc : Loc)
    (acc : Nat) : Prod Nat (Prod Nat Loc) :=
  if h : idx < chars.size then
    let c := chars[idx]
    if isDigit c then
      let d := c.toNat - '0'.toNat
      readDigits chars (idx + 1) (advanceChar c loc) (acc * 10 + d)
    else
      (idx, acc, loc)
  else
    (idx, acc, loc)
termination_by chars.size - idx

private theorem readDigits_ge (chars : Array Char) (idx : Nat) (loc : Loc)
    (acc : Nat) : idx <= (readDigits chars idx loc acc).1 := by
  unfold readDigits
  split
  . dsimp only
    split
    . have ih := readDigits_ge chars (idx + 1) (advanceChar chars[idx] loc)
        (acc * 10 + (chars[idx].toNat - '0'.toNat))
      omega
    . exact Nat.le_refl idx
  . exact Nat.le_refl idx
termination_by chars.size - idx

private def readIdent (chars : Array Char) (idx : Nat) (loc : Loc)
    (acc : String) : Prod Nat (Prod String Loc) :=
  if h : idx < chars.size then
    let c := chars[idx]
    if isIdentCont c then
      readIdent chars (idx + 1) (advanceChar c loc) (acc.push c)
    else
      (idx, acc, loc)
  else
    (idx, acc, loc)
termination_by chars.size - idx

private theorem readIdent_ge (chars : Array Char) (idx : Nat) (loc : Loc)
    (acc : String) : idx <= (readIdent chars idx loc acc).1 := by
  unfold readIdent
  split
  . dsimp only
    split
    . have ih := readIdent_ge chars (idx + 1) (advanceChar chars[idx] loc)
        (acc.push chars[idx])
      omega
    . exact Nat.le_refl idx
  . exact Nat.le_refl idx
termination_by chars.size - idx

private def keywordOrIdent (s : String) : TokenKind :=
  match s with
  | "fun"      => .kwFun
  | "let"      => .kwLet
  | "true"     => .kwTrue
  | "false"    => .kwFalse
  | "if"       => .kwIf
  | "else"     => .kwElse
  | "comptime" => .kwComptime
  | "using"    => .kwUsing
  | "expose"   => .kwExpose
  | _          => .ident s

private def lexLoop (chars : Array Char) (idx0 : Nat) (loc0 : Loc)
    (acc : Array Token) : Except FunError (Array Token) :=
  match hEq : skipWsAndComments chars idx0 loc0 with
  | (idx, loc) =>
    have hS : idx0 <= idx := by
      have hGe := skipWsAndComments_ge chars idx0 loc0
      rw [hEq] at hGe
      exact hGe
    if h : idx < chars.size then
      let c := chars[idx]
      if isDigit c then
        match hR : readDigits chars idx loc 0 with
        | (idx', val, loc') =>
          if hAdv : idx < idx' then
            lexLoop chars idx' loc' (acc.push { kind := .intLit val, loc })
          else
            .error (FunError.lex loc "internal lexer error on integer literal")
      else if isIdentStart c then
        match hR : readIdent chars idx loc "" with
        | (idx', name, loc') =>
          if hAdv : idx < idx' then
            let kind := keywordOrIdent name
            lexLoop chars idx' loc' (acc.push { kind, loc })
          else
            .error (FunError.lex loc "internal lexer error on identifier")
      else
        let nextLoc := advanceChar c loc
        match c with
        | '(' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .lparen, loc })
        | ')' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .rparen, loc })
        | '{' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .lbrace, loc })
        | '}' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .rbrace, loc })
        | ',' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .comma, loc })
        | ';' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .semi, loc })
        | '=' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '=' then
              let loc' := advanceChar '=' nextLoc
              lexLoop chars (idx + 2) loc' (acc.push { kind := .eqeq, loc })
            else
              lexLoop chars (idx + 1) nextLoc (acc.push { kind := .eq, loc })
          else
            lexLoop chars (idx + 1) nextLoc (acc.push { kind := .eq, loc })
        | '!' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '=' then
              let loc' := advanceChar '=' nextLoc
              lexLoop chars (idx + 2) loc' (acc.push { kind := .bangEq, loc })
            else
              lexLoop chars (idx + 1) nextLoc (acc.push { kind := .bang, loc })
          else
            lexLoop chars (idx + 1) nextLoc (acc.push { kind := .bang, loc })
        | '<' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '=' then
              let loc' := advanceChar '=' nextLoc
              lexLoop chars (idx + 2) loc' (acc.push { kind := .le, loc })
            else
              lexLoop chars (idx + 1) nextLoc (acc.push { kind := .lt, loc })
          else
            lexLoop chars (idx + 1) nextLoc (acc.push { kind := .lt, loc })
        | '>' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '=' then
              let loc' := advanceChar '=' nextLoc
              lexLoop chars (idx + 2) loc' (acc.push { kind := .ge, loc })
            else
              lexLoop chars (idx + 1) nextLoc (acc.push { kind := .gt, loc })
          else
            lexLoop chars (idx + 1) nextLoc (acc.push { kind := .gt, loc })
        | '&' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '&' then
              let loc' := advanceChar '&' nextLoc
              lexLoop chars (idx + 2) loc' (acc.push { kind := .andAnd, loc })
            else
              let msg := "unexpected character `&` (expected `&&`)"
              .error (FunError.lex loc msg)
          else
            let msg := "unexpected character `&` at end of input"
            .error (FunError.lex loc msg)
        | '|' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '|' then
              let loc' := advanceChar '|' nextLoc
              lexLoop chars (idx + 2) loc' (acc.push { kind := .orOr, loc })
            else
              let msg := "unexpected character `|` (expected `||`)"
              .error (FunError.lex loc msg)
          else
            let msg := "unexpected character `|` at end of input"
            .error (FunError.lex loc msg)
        | '+' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .plus, loc })
        | '/' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .slash, loc })
        | ':' =>
          lexLoop chars (idx + 1) nextLoc (acc.push { kind := .colon, loc })
        | '-' =>
          if h2 : idx + 1 < chars.size then
            if chars[idx + 1] == '>' then
              let loc' := advanceChar '>' (advanceChar '-' loc)
              lexLoop chars (idx + 2) loc' (acc.push { kind := .arrow, loc })
            else
              let msg := "unexpected character `-` (expected `->`)"
              .error (FunError.lex loc msg)
          else
            let msg := "unexpected character `-` at end of input"
            .error (FunError.lex loc msg)
        | _ =>
          .error (FunError.lex loc s!"unexpected character `{c}`")
    else
      .ok (acc.push { kind := .eof, loc })
termination_by chars.size - idx0
decreasing_by all_goals omega

end Lexer

/-- Reserves keywords (`fun`/`let`/`true`/`false`/`if`/`else`/`comptime`/
    `using`/`expose`) and always appends a trailing `.eof` sentinel token. -/
public def tokenize (src : String) : Except FunError (Array Token) :=
  let chars := src.toList.toArray
  Lexer.lexLoop chars 0 Loc.start #[]

end Fun.Syntax
