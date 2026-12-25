import Batteries.Linter
import TauCeti.RingTheory.WittVector.DeterminantLine.Existence
import TauCeti.RingTheory.Filtration.Demazure.CompleteFlag
open Lean Batteries.Linter in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.RingTheory.WittVector.DeterminantLine.Existence, `TauCeti.RingTheory.Filtration.Demazure.CompleteFlag, `TauCeti.Order.ModularLattice.CovByChain]
  let ds := (← getDeclsInPackage `TauCeti).filter fun n ↦ match env.getModuleFor? n with
    | some m => mods.contains m | none => false
  let ls ← getChecks (slow := true) (runAlways := none) (runOnly := none)
  let r ← lintCore ds ls
  for (l, m) in r do logInfo m!"{l.name}: {m.toList.map fun x => (x.1, x.2)}"
  logInfo m!"{ds.size} {ls.size}"
#print axioms TauCeti.WittVector.existsUnique_isCanonicalDetLineEquiv
#check @TauCeti.WittVector.existsUnique_isCanonicalDetLineEquiv
#check @Ideal.DemazureFiltration.reflTransGen_completeFlag
#check @TauCeti.IsCovByChain.exists_of_covBy
