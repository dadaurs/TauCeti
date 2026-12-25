import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.ExactType
import TauCeti.LinearAlgebra.ExteriorPower.Spanning
import TauCeti.RingTheory.Perfect.PointModule.ExteriorPower
import TauCeti.RingTheory.Filtration.Demazure.Principal
import Batteries.Linter
open TauCeti TauCeti.AffineGrassmannian Lean Meta Batteries.Tactic.Lint
#eval show CoreM Unit from do
  let env ← getEnv
  let ls ← getChecks (slow := true) (runAlways := none) (runOnly := none)
  let ds := env.constants.fold (init := #[]) fun a n _ => match env.getModuleIdxFor? n with
    | some i => if [`TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections, `TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.ExactType, `TauCeti.LinearAlgebra.ExteriorPower.Spanning, `TauCeti.RingTheory.Perfect.PointModule.ExteriorPower, `TauCeti.RingTheory.Filtration.Demazure.Principal].contains env.header.moduleNames[i.toNat]! && !n.isInternal then a.push n else a
    | none => a
  logInfo m!"{ds}"
  let r ← lintCore ds ls
  for (l, m) in r do
    for (n, e) in m do logInfo m!"{l.name} {n}: {e}"
