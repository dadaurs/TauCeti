import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.CategoryTheory.Monoidal.TensorPow.Mul
import Lean
open Lean Elab Command
run_cmd
  let env ← getEnv
  let mods := #[`TauCeti.RingTheory.Perfect.PointModule.VCover, `TauCeti.RingTheory.Perfect.PointModule.Pow,
    `TauCeti.RingTheory.Perfect.PointModule.Basic, `TauCeti.Algebra.Category.Ring.PerfAlg,
    `TauCeti.CategoryTheory.Monoidal.TensorPow.Mul, `TauCeti.RingTheory.Flat.Reduced.PrimeDetection,
    `TauCeti.RingTheory.RingHom.VCover.FiniteFamily]
  let mut bad := #[]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "{m}"
    for c in env.header.moduleData[i]!.constNames do
      n := n + 1
      let ax ← liftCoreM (collectAxioms c)
      if ax.any fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound then bad := bad.push (c, ax)
  logInfo m!"{n} {bad}"
