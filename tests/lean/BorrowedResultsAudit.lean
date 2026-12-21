module
import Aeneas
import Lean.Replay
import Lean.Util.CollectAxioms

open Aeneas Aeneas.Std Aeneas.Std.WP

-- Instantiate this independent obligation with the generated function below.
private def expectedSequential (f : U32 → U32 → Bool → Result U32) : Prop :=
  ∀ (a b : U32) (stop : Bool),
    f a b stop ⦃ r => r = if stop then a else 0#u32 ⦄

open Lean in
run_cmd do
  let base ← getEnv
  let target := `borrowed_results.sequential_spec
  let fn := `borrowed_results.sequential
  -- Read both modules without importing their declarations or loading a second
  -- copy of Aeneas. The private part includes the actual theorem bodies.
  let mut available : _root_.Std.HashMap Name ConstantInfo := {}
  for mod in [`BorrowedResults, `BorrowedResultsProof] do
    let p ← findOLean mod
    let parts ← readModuleDataParts #[p, p.addExtension "server", p.addExtension "private"]
    let some (data, _) := parts.back? | throwError "missing data for {mod}"
    for ci in data.constants do
      if available.contains ci.name || (base.find? ci.name).isSome then
        throwError "duplicate declaration {ci.name}"
      available := available.insert ci.name ci
    if mod == `BorrowedResults && (!available.contains fn || available.contains target) then
      throwError "expected the generated function but no proof in {mod}"

  let some (.thmInfo thm) := available[target]?
    | throwError "expected a theorem named {target}"
  let some (.defnInfo expected) := base.find? ``expectedSequential
    | throwError "missing independent sequential obligation"
  let f := FVarId.mk `source
  let localFn := mkFVar f
  -- Scalar literals contain local bound proofs with module-specific names.
  -- Compare after expanding those proofs. Replay still checks the originals.
  let actual := thm.type.replace fun t =>
    if t.isConstOf fn then some localFn else
    match t with
    | .const n [] => match available[n]? with
      | some (.thmInfo aux) => some aux.value
      | _ => none
    | _ => none
  let wanted := expected.value.bindingBody!.instantiate1 localFn
  let lctx := LocalContext.mkLocalDecl {} f `source expected.value.bindingDomain!
  let .ok true := Kernel.isDefEq base lctx actual wanted
    | throwError "unexpected statement for {target}: {thm.type}"
  unless thm.levelParams.isEmpty do throwError "unexpected universe parameters"

  -- Check library dependencies transitively and reject new axioms outright.
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut work := [target]
  let mut decls : _root_.Std.HashMap Name ConstantInfo := {}
  while let n :: rest := work do
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    if (base.find? n).isSome then
      for ax in ← collectAxioms n do
        unless allowed.contains ax do
          throwError "{target} depends on disallowed axiom {ax}"
      continue
    let some ci := available[n]? | throwError "missing dependency {n}"
    if let .axiomInfo _ := ci then throwError "unexpected axiom {n}"
    if ci.isUnsafe || ci.isPartial then
      throwError "cannot replay unsafe or partial dependency {n}"
    decls := decls.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      work := dep :: work
  let checked ← base.toKernelEnv.replay decls
  unless (checked.find? target).isSome do
    throwError "{target} was not replayed"
