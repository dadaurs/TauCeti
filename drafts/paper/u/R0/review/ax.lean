
import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.RingTheory.Perfect.PointModule.VCover
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.Algebra.Category.Ring.PerfAlg,`TauCeti.RingTheory.Perfect.PointModule.Basic,`TauCeti.RingTheory.Perfect.PointModule.Pow,`TauCeti.RingTheory.Perfect.PointModule.VCover,`TauCeti.CategoryTheory.Monoidal.TensorPow.Mul,`TauCeti.RingTheory.Flat.Reduced.PrimeDetection,`TauCeti.RingTheory.RingHom.VCover.FiniteFamily]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "x {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n+1
      let ax ← collectAxioms c
      for a in ax do
        unless [`propext,`Classical.choice,`Quot.sound].contains a do logInfo m!"{c}: {a}"
  logInfo m!"checked {n}"
