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
#print axioms Ideal.DemazureFiltration.isCovByChain
#print axioms Ideal.DemazureFiltration.exists_of_isCovByChain
#print axioms Ideal.DemazureFiltration.exists_completeFlag_forall_N_eq
#print axioms Ideal.DemazureFiltration.reflTransGen_completeFlag
#print axioms TauCeti.IsCovByChain.monotone
#print axioms TauCeti.IsCovByChain.le
#print axioms TauCeti.IsCovByChain.zero_iff
#print axioms TauCeti.IsCovByChain.tail
#print axioms TauCeti.IsCovByChain.cons
#print axioms TauCeti.IsCovByChain.exists_of_covBy
#print axioms TauCeti.IsCovByChain.reflTransGen
