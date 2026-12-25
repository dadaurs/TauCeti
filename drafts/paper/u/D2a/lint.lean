import Batteries.Linter
import TauCeti.RingTheory.WittVector.DeterminantLine.Canonical
import TauCeti.RingTheory.RingHom.VCover.PerfectField
open Lean Batteries.Linter in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.RingTheory.WittVector.DeterminantLine.Canonical, `TauCeti.RingTheory.RingHom.VCover.PerfectField, `TauCeti.RingTheory.Filtration.BaseChange.Defs, `TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra]
  let ds := (← getDeclsInPackage `TauCeti).filter fun n ↦ match env.getModuleFor? n with
    | some m => mods.contains m | none => false
  let ls ← getChecks (slow := true) (runAlways := none) (runOnly := none)
  let r ← lintCore ds ls
  for (l, m) in r do logInfo m!"{l.name}: {m.toList.map fun x => (x.1, x.2)}"
  logInfo m!"{ds.size} {ls.size}"
universe u
open TensorProduct TauCeti TauCeti.WittVector
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p A) Q] {κ κ' : Type} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}
/-- the old form -/
example (hI : I = Ideal.span {(p : WittVector p A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) (e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine)
    (h : ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
      letI := (WittVector.map (p := p) φ).toAlgebra
      have hK := lTensor_subtype_injective_of_eq_span_p hI K
      haveI := isMaximal_map_of_eq_span_p hI K
      ∀ x : F.detLine,
        (G.baseChange (WittVector p K) hK).detLineAdicEquiv
            (G.detLineBaseChangeEquiv (WittVector p K) hK (1 ⊗ₜ e x)) =
          (F.baseChange (WittVector p K) hK).detLineAdicEquiv
            (F.detLineBaseChangeEquiv (WittVector p K) hK (1 ⊗ₜ x))) :
    IsCanonicalDetLineEquiv hI F G e := by
  refine (isCanonicalDetLineEquiv_iff hI).2 fun K _ _ _ inst φ hφ x ↦ ?_
  obtain rfl : inst = (WittVector.map φ).toAlgebra := Algebra.algebra_ext _ _ fun r ↦ congr($hφ r)
  let := (WittVector.map (p := p) φ).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  have h := h K φ x
  rwa [G.detLineAdicEquiv_detLineBaseChangeEquiv, F.detLineAdicEquiv_detLineBaseChangeEquiv] at h
example (hI : I = Ideal.span {(p : WittVector p A)}) {F : I.DemazureFiltration μ Q}
    {G : I.DemazureFiltration ν Q} {e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine}
    (he : IsCanonicalDetLineEquiv hI F G e)
    {B : Type u} [CommRing B] [IsReduced B] (f : A →+* B) :
    letI := (WittVector.map (p := p) f).toAlgebra
    have hk := lTensor_subtype_injective_of_eq_span_p hI B
    IsCanonicalDetLineEquiv (p := p)
      (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
      (F.baseChange (WittVector p B) hk) (G.baseChange (WittVector p B) hk)
      ((F.detLineBaseChangeEquiv (WittVector p B) hk).symm ≪≫ₗ
        e.baseChange (WittVector p A ⧸ I) (WittVector p B ⧸ I.map (algebraMap (WittVector p A) (WittVector p B))) _ _ ≪≫ₗ
          G.detLineBaseChangeEquiv (WittVector p B) hk) := by
  letI := (WittVector.map (p := p) f).toAlgebra
  exact he.baseChange (f := f) rfl _
