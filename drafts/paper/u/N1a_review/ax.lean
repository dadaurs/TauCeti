import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing
import TauCeti.AlgebraicGeometry.Sites.Big.Pullback
import Lean
open Lean Elab Command
def mods : List Name := [`TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful, `TauCeti.RingTheory.Perfect.PointModule.Hom, `TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion, `TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing, `TauCeti.AlgebraicGeometry.Sites.Big.Pullback]
run_cmd do
  let env ← getEnv
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      if n.isInternal then continue
      let ax ← liftCoreM (collectAxioms n)
      logInfo m!"{isPrivateName n} {n}: {ax.toList}"
