import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing
import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.Sites.Big.Pullback
import Mathlib.Tactic.Linter
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := [`TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic,`TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections,`TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback,`TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful,`TauCeti.RingTheory.Perfect.PointModule.Hom,`TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing,`TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion,`TauCeti.AlgebraicGeometry.Sites.Big.Pullback]
  for m in mods do
    let some i := env.getModuleIdx? m | logInfo m!"missing {m}"
    for n in env.header.moduleData[i]!.constNames do
      if n.isInternal then continue
      let ax ← liftCoreM (collectAxioms n)
      logInfo m!"{m}: {n}: {ax}"
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
#lint in TauCeti.RingTheory.Perfect.PointModule.Hom
#lint in TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing
#lint in TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
#lint in TauCeti.AlgebraicGeometry.Sites.Big.Pullback
