module

public import Fun.Common.Error
import Fun.Pipeline

namespace Tools.Verify

open Fun.Common
open Fun.Pipeline

/-- Directive `// expected-error {{msg}}` (with relative `@+N`/`@-N` line
    offsets), verified 1-to-1 by line and `toString err` substring. -/
public structure ExpectedDiag where
  line : Nat
  msg  : String
  deriving Repr, BEq

private structure ScanRes (A : Type) where
  val  : A
  rest : List Char

private structure MatchState where
  remaining : List FunError
  unmatched : List ExpectedDiag

private def skipSpaces : List Char -> List Char
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\r' then skipSpaces rest else c :: rest
  | [] => []

private def parseDigits :
    List Char -> Nat -> Bool -> Option (ScanRes Nat)
  | c :: rest, acc, hasDigit =>
    if '0' <= c && c <= '9' then
      parseDigits rest (acc * 10 + (c.toNat - '0'.toNat)) true
    else if hasDigit then
      some { val := acc, rest := c :: rest }
    else
      none
  | [], acc, true => some { val := acc, rest := [] }
  | [], _, false => none

private def takeUntilClose (acc : List Char) :
    List Char -> Option (ScanRes String)
  | '}' :: '}' :: rest => some { val := String.ofList acc.reverse, rest }
  | c :: rest => takeUntilClose (c :: acc) rest
  | [] => none

private def applyOffset (lineNum : Nat) (isAdd : Bool) (rest : List Char) :
    Except String (ScanRes Nat) :=
  match parseDigits rest 0 false with
  | none =>
    .error s!"line {lineNum}: invalid offset in expected-error"
  | some { val := n, rest := afterNum } =>
    if n == 0 then
      .error s!"line {lineNum}: expected-error offset must be positive"
    else if isAdd then
      .ok { val := lineNum + n, rest := afterNum }
    else if lineNum <= n then
      .error s!"line {lineNum}: expected-error@-{n} refers before line 1"
    else
      .ok { val := lineNum - n, rest := afterNum }

private def parseOffset (lineNum : Nat) :
    List Char -> Except String (ScanRes Nat)
  | '@' :: '+' :: rest => applyOffset lineNum true rest
  | '@' :: '-' :: rest => applyOffset lineNum false rest
  | '@' :: _ :: _ =>
    .error s!"line {lineNum}: expected '+' or '-' after '@' in expected-error"
  | '@' :: [] =>
    .error s!"line {lineNum}: invalid offset in expected-error"
  | cs@(c :: _) =>
    if c == ' ' || c == '\t' || c == '\r' || c == '{' then
      .ok { val := lineNum, rest := cs }
    else
      .error s!"line {lineNum}: malformed expected-error directive"
  | [] =>
    .error ("line " ++ toString lineNum ++
      ": missing '{{...}}' in expected-error")

private def parseMessage (lineNum : Nat) (cs : List Char) :
    Except String String :=
  match skipSpaces cs with
  | '{' :: '{' :: body =>
    match takeUntilClose [] body with
    | some { val := msg, rest := tail } =>
      if !(skipSpaces tail).isEmpty then
        .error s!"line {lineNum}: unexpected trailing text in expected-error"
      else if msg.trimAscii.isEmpty then
        .error s!"line {lineNum}: empty message in expected-error"
      else
        .ok msg
    | none =>
      .error ("line " ++ toString lineNum ++
        ": unterminated '{{' in expected-error")
  | _ =>
    .error ("line " ++ toString lineNum ++
      ": missing '{{...}}' in expected-error")

private def extractComment (line : String) : Option String :=
  match line.splitOn "//" with
  | [] | [_] => none
  | _ :: rest => some (String.intercalate "//" rest)

private def parseLine (lineNum : Nat) (line : String) :
    Except String (Option ExpectedDiag) := do
  let some comment := extractComment line | return none
  if !comment.contains "expected-error" then
    return none
  match comment.splitOn "expected-error" with
  | [] | [_] => return none
  | _ :: rest =>
    let after := String.intercalate "expected-error" rest
    let offset <- parseOffset lineNum after.toList
    let msg <- parseMessage lineNum offset.rest
    return some { line := offset.val, msg }

private def parseLines (lineNum : Nat) (acc : List ExpectedDiag) :
    List String -> Except String (List ExpectedDiag)
  | [] => .ok acc.reverse
  | line :: rest => do
    match <- parseLine lineNum line with
    | some diag => parseLines (lineNum + 1) (diag :: acc) rest
    | none => parseLines (lineNum + 1) acc rest

public def parseExpected (src : String) : Except String (List ExpectedDiag) :=
  parseLines 1 [] (src.splitOn "\n")

private def diagMatches (exp : ExpectedDiag) (err : FunError) : Bool :=
  err.loc.line == exp.line && (toString err).contains exp.msg

private def takeFirstMatch (exp : ExpectedDiag) :
    List FunError -> Option (List FunError)
  | [] => none
  | err :: rest =>
    if diagMatches exp err then
      some rest
    else
      match takeFirstMatch exp rest with
      | some rest' => some (err :: rest')
      | none => none

private def matchStep (state : MatchState) (exp : ExpectedDiag) : MatchState :=
  match takeFirstMatch exp state.remaining with
  | some rem' => { state with remaining := rem' }
  | none => { state with unmatched := exp :: state.unmatched }

public def matchDiagnostics (actual : List FunError)
    (expected : List ExpectedDiag) : Except String Unit :=
  let final := expected.foldl matchStep { remaining := actual, unmatched := [] }
  let unmatchedExpected := final.unmatched.reverse
  if unmatchedExpected.isEmpty && final.remaining.isEmpty then
    .ok ()
  else
    let expMsgs := unmatchedExpected.map fun exp =>
      s!"error: expected error at line {exp.line} not seen: {exp.msg}"
    let actMsgs := final.remaining.map fun err =>
      s!"error: unexpected error: {toString err}"
    .error (String.intercalate "\n" (expMsgs ++ actMsgs))

public def verifyDiagnostics (src : String) : Except String Unit := do
  let expected <- parseExpected src
  let actual := match compileSource src with
    | .ok _ => []
    | .error err => [err]
  matchDiagnostics actual expected

end Tools.Verify
