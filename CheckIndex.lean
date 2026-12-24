import BJ2026
import Lean

/-!
Verify both proof indexes against the environment imported by the root module.
A reference must have the stated qualified name, module and source line.
Each proved entry must cite a theorem. Every principal statement listed
for a numbered result must itself be a theorem cited for that result.
-/

open Lean

private def readIndexField {α : Type} [FromJson α] (j : Json) (k : String) :
    Elab.Command.CommandElabM α := do
  match j.getObjValAs? α k with
  | .ok value => return value
  | .error e => throwError "invalid proof index field {k} ({e})"

private def readProofIndex (path : String) (expected : Nat) :
    Elab.Command.CommandElabM (Array Json) := do
  let data ← IO.FS.readFile path
  let .ok json := Json.parse data | throwError "invalid JSON in {path}"
  let entries : Array Json ← readIndexField json "entries"
  unless entries.size == expected do throwError "{path} has {entries.size} entries, expected {expected}"
  return entries

run_cmd do
  let env ← getEnv
  let journal ← readProofIndex "BJ2026-lean.json" 67
  let equations ← readProofIndex "BJ2026-equations.json" 135
  let tex := ((← IO.FS.readFile "BJ2026.tex").splitOn "\n").toArray
  for e in equations do
    let id : String ← readIndexField e "id"
    let line : Nat ← readIndexField e "tex_line"
    let label := "\\label{e:" ++ id ++ "}"
    unless line > 0 && line ≤ tex.size && (tex[line - 1]!).contains label do
      throwError "missing {label} at source line {line}"
  let entries := journal ++ equations
  let mut names : NameSet := {}
  let mut total : Nat := 0
  for e in entries do
    let label : String ← readIndexField e "label"
    let status : String ← readIndexField e "status"
    let refs : Array Json ← readIndexField e "references"
    if refs.isEmpty then throwError "{label} has no source links"
    let mut hasTheorem := false
    for ref in refs do
      let s : String ← readIndexField ref "name"
      let file : String ← readIndexField ref "file"
      let line : Nat ← readIndexField ref "line"
      let id := s.toName
      let some info := env.find? id | throwError "{label} refers to missing declaration {s}"
      let some idx := env.getModuleIdxFor? id | throwError "missing owner for {s}"
      let owner := env.header.moduleNames[idx.toNat]!
      let src := (owner.toString.replace "." "/") ++ ".lean"
      unless src == file do throwError "{label} links {s} to {file} instead of {src}"
      let some r ← findDeclarationRanges? id | throwError "missing source range for {s}"
      let actual := r.selectionRange.pos.line
      unless actual == line do throwError "{s} is at line {actual} of {src}, index has {line}"
      if info.isTheorem then hasTheorem := true
      names := names.insert id
      total := total + 1
    if status == "proved" && !hasTheorem then
      throwError "{label} has no linked theorem"
  logInfo m!"Verified {total} source links to {names.toList.length} declarations across {journal.size} journal entries and {equations.size} displays."

  let guide ← readProofIndex "BJ2026-map.json" 67
  let mut principal : NameSet := {}
  let mut results : NameSet := {}
  for row in guide, record in journal do
    let key : String ← readIndexField row "id"
    let recordKey : String ← readIndexField record "id"
    unless key == recordKey do throwError "different entries {key} and {recordKey}"
    let kind : String ← readIndexField row "kind"
    unless ["Theorem", "Lemma", "Proposition", "Corollary"].contains kind do continue
    let declarations : Array String ← readIndexField row "declarations"
    if declarations.isEmpty then throwError "{key} has no principal theorem"
    let refs : Array Json ← readIndexField record "references"
    let mut cited : NameSet := {}
    for ref in refs do
      let name : String ← readIndexField ref "name"
      cited := cited.insert name.toName
    for name in declarations do
      let id := name.toName
      unless cited.contains id do throwError "{key} does not cite {name}"
      let some info := env.find? id | throwError "missing principal declaration {name}"
      unless info.isTheorem do throwError "{name} for {key} is not a theorem"
      principal := principal.insert id
    results := results.insert key.toName
  unless results.toList.length == 31 && principal.toList.length == 58 do
    throwError "expected 31 numbered results and 58 distinct principal theorems"
  logInfo m!"Verified that all {principal.toList.length} principal declarations for the {results.toList.length} numbered results are theorems cited by their own entries."
