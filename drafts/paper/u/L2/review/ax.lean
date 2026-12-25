import Mathlib.Tactic.Linter
import Batteries.Linter
import TauCeti.Algebra.Module.ProjectiveLattice.Rank
import TauCeti.Algebra.Module.ProjectiveLattice.Reduction
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
import TauCeti.RingTheory.Perfect.PointModule.Quotient
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
#lint in TauCeti.Algebra.Module.ProjectiveLattice.Rank
#lint in TauCeti.Algebra.Module.ProjectiveLattice.Reduction
#lint in TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
#lint in TauCeti.RingTheory.Perfect.PointModule.Quotient
#lint in TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction
#lint in TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in [`TauCeti.Algebra.Module.ProjectiveLattice.Rank, `TauCeti.Algebra.Module.ProjectiveLattice.Reduction, `TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient, `TauCeti.RingTheory.Perfect.PointModule.Quotient, `TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction, `TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded] do
    let some i := env.getModuleIdx? m | throwError "no"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let ax ← liftCoreM (collectAxioms c)
      let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
      unless isPrivateName c do logInfo m!"{c} {if bad.isEmpty then m!"ok" else m!"BAD {bad}"}"
