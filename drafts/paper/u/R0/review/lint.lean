import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.RingTheory.Perfect.PointModule.VCover
import Batteries.Linter
open Lean Batteries.Linter in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.Algebra.Category.Ring.PerfAlg,`TauCeti.RingTheory.Perfect.PointModule.Basic,`TauCeti.RingTheory.Perfect.PointModule.Pow,`TauCeti.RingTheory.Perfect.PointModule.VCover,`TauCeti.CategoryTheory.Monoidal.TensorPow.Mul,`TauCeti.RingTheory.Flat.Reduced.PrimeDetection,`TauCeti.RingTheory.RingHom.VCover.FiniteFamily]
  let mut ds := #[]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "x {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      unless ← isAutoDecl c do ds := ds.push c
  let ls ← getChecks false none none
  let r ← lintCore ds ls
  for (l, m) in r do
    for (n, msg) in m.toList do logInfo m!"{l.name} {n}: {msg}"
  logInfo m!"linted {ds.size} with {ls.size}"
