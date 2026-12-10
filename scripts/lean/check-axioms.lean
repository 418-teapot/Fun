module

import Lean
import Proof

open Lean

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def isProofDecl (name : Name) : Bool :=
  (privateToUserName name).getRoot == `Proof

private def checkProofAxioms : CoreM Unit := do
  let env <- getEnv
  let mut names : Array Name := #[]
  for (name, _) in env.constants do
    if isProofDecl name then
      names := names.push name
  let sorted := names.qsort Name.lt
  let mut hasEvalCorrect := false
  for name in sorted do
    if name == `Proof.Runtime.eval_correct then
      hasEvalCorrect := true
    let axioms <- collectAxioms name
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "disallowed axiom {ax} in {name}"
  if sorted.isEmpty then
    throwError "no Proof.* declarations found"
  if !hasEvalCorrect then
    throwError "missing expected declaration Proof.Runtime.eval_correct"
  IO.println s!"check-axioms: OK ({sorted.size} Proof.* declarations)"

#eval checkProofAxioms
