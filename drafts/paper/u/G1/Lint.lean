import Batteries.Linter
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Ample
open Lean Batteries.Linter in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Ample, `TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType, `TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul.Epi]
  let ds := (← getDeclsInPackage `TauCeti).filter fun n ↦ match env.getModuleFor? n with
    | some m => mods.contains m | none => false
  let ls ← getChecks (slow := true) (runAlways := none) (runOnly := none)
  let r ← lintCore ds ls
  for (l, m) in r do logInfo m!"{l.name}: {m.toList.map fun x => (x.1, x.2)}"
  logInfo m!"{ds.size} {ls.size}"
