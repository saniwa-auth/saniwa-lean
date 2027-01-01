import Saniwa
import Saniwa.Lemmas
import Tests.Load
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Array Name := #[]
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    unless [`Saniwa, `Tests].contains moduleName.getRoot do continue
    for name in data.constNames do
      if env.find? name matches some (.thmInfo _) then
        let extra := (← liftCoreM (collectAxioms name)).filter (!allowed.contains ·)
        unless extra.isEmpty do logError m!"{name} uses the axioms {extra}"
        checked := checked.push name
  let required := [``Saniwa.Model.add_duration, `Subject.lend.gives, ``lentBookNotAvailable,
    ``dueDateAfterLoan, ``unknownLoanDisabled]
  for name in required do
    unless checked.contains name do logError m!"{name} was not checked"
