import TauCeti.RingTheory.WittVector.DeterminantLine.Canonical
open Lean in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`TauCeti.RingTheory.WittVector.DeterminantLine.Canonical, `TauCeti.RingTheory.Filtration.BaseChange.Defs,`TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra] do
    let some i := env.getModuleIdx? m | throwError "no"
    let mut s : NameSet := {}
    for n in env.header.moduleData[i]!.constNames do
      let some c := env.find? n | continue
      for u in c.getUsedConstantsAsSet do
        if let some k := env.getModuleFor? u then
          if (`TauCeti).isPrefixOf k || k == `Mathlib.FieldTheory.Perfect || k == `Mathlib.RingTheory.Flat.TorsionFree then s := s.insert k
    logInfo m!"{m}: {s.toList}"
