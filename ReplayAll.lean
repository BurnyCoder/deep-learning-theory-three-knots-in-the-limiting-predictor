import Lean
import Lean.Replay

/-!
Run after compiling ThreeKnots.lean, KnotAudit.lean and LimitCheck.lean to .olean files.
Import only the dependencies of ThreeKnots. Then replay the declarations
of all three project modules in order through Lean's kernel without invoking
the project tactics. Exclude only generated unsafe compiler artifacts and list their names.
Fail on axioms, partial definitions, or unsafe declarations of other kinds.
-/
open Lean

def replayOne (env : Environment) (data : ModuleData) (label : String) : IO Environment := do
  let mut newDecls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe then
      unless (!c.isTheorem && !c.isAxiom &&
              (c.name.toString.endsWith "._cstage1" || c.name.toString.endsWith "._cstage2")) do
        throw <| IO.userError s!"unexpected unsafe declaration {c.name}"
      IO.println s!"Excluded unsafe compiler item {c.name}"
      continue
    if c.isPartial || c.isAxiom then
      throw <| IO.userError s!"unexpected declaration {c.name}"
    if env.contains c.name || newDecls.contains c.name then
      throw <| IO.userError s!"already present {c.name}"
    newDecls := newDecls.insert c.name c
  let out ← env.replay newDecls
  for c in data.constants do
    if c.isUnsafe then continue
    unless (out.checked.get.find? c.name).isSome do
      throw <| IO.userError s!"missing after replay {c.name}"
  let roots := data.constants.filter (fun c => c.isTheorem)
  let action : CollectAxioms.M Unit := do
    for c in roots do
      CollectAxioms.collect c.name
  let (_, state) := (action.run out).run {}
  IO.println s!"{label} kernel replay passed for {newDecls.size} declarations, including {roots.size} theorem constants"
  IO.println s!"Axioms reached by all theorem constants in {label} {state.axioms}"
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax}"
  return out

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (base, _) ← readModuleData "ThreeKnots.olean"
  let (audit, _) ← readModuleData "KnotAudit.olean"
  let (review, _) ← readModuleData "LimitCheck.olean"
  let env ← importModules base.imports {} (trustLevel := 0)
  if env.contains `ThreeKnots.iterated_three_knots || env.contains `KnotAudit.same_experiment then
    throw <| IO.userError "project declarations already imported"
  let first ← replayOne env base "ThreeKnots"
  let second ← replayOne first audit "KnotAudit"
  let result ← replayOne second review "LimitCheck"
  for name in [`ThreeKnots.iterated_three_knots, `KnotAudit.all_choices,
               `KnotAudit.improve_family, `KnotAudit.same_experiment,
               `LimitCheck.derivative_check, `LimitCheck.real_parameters,
               `LimitCheck.two_for_the_example, `LimitCheck.two_from_three] do
    unless (result.checked.get.find? name).isSome do
      throw <| IO.userError s!"missing {name}"
  IO.println "All three modules verified from their dependencies."
