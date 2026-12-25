import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Sigma
import TauCeti.LinearAlgebra.ExteriorAlgebra.WedgeKer
import TauCeti.LinearAlgebra.Matrix.Determinant.WeightTriangular
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods : List Name := [`TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Graded, `TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Adapted, `TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic, `TauCeti.LinearAlgebra.LinearIndependent.Sigma, `TauCeti.LinearAlgebra.ExteriorAlgebra.WedgeKer, `TauCeti.LinearAlgebra.Matrix.Determinant.WeightTriangular]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no {m}"
    let mut n : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n+1
      let ax : Array Name ← liftCoreM (Lean.collectAxioms c)
      for a in ax do
        unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do logError m!"{c} uses {a}"
      if !c.isInternal && !isPrivateName c then logInfo m!"DECL {c} : {ax.size} {c.isInternalDetail}"
    logInfo m!"{m}: {n} constants"
