import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
import TauCeti.Algebra.Module.ProjectiveLattice.Reduction
import TauCeti.Algebra.Module.ProjectiveLattice.Rank
import TauCeti.RingTheory.Perfect.PointModule.Quotient
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
import Lean
import Batteries.Tactic.Lint
open Lean Elab Command
def mods : List Name := [`TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded,
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction,
`TauCeti.Algebra.Module.ProjectiveLattice.Reduction,`TauCeti.Algebra.Module.ProjectiveLattice.Rank,
`TauCeti.RingTheory.Perfect.PointModule.Quotient,`TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient]
run_cmd do
  let env ← getEnv
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      if n.isInternalDetail then continue
      let ax ← liftCoreM (collectAxioms n)
      let bad := ax.filter fun a => !([`propext,`Classical.choice,`Quot.sound].contains a)
      logInfo m!"{n} : bad={bad.toList}"
