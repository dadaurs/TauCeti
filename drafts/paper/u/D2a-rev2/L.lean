import Batteries.Linter
import TauCeti.RingTheory.WittVector.DeterminantLine.Canonical
import TauCeti.RingTheory.RingHom.VCover.PerfectField
open Lean Batteries.Linter in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.RingTheory.WittVector.DeterminantLine.Canonical, `TauCeti.RingTheory.RingHom.VCover.PerfectField, `TauCeti.RingTheory.RingHom.VCover.PerfectRefinement, `TauCeti.RingTheory.Flat.Reduced.PerfectField, `TauCeti.RingTheory.Filtration.BaseChange.Defs, `TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra]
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

/-- the form of the interface -/
example (hI : I = Ideal.span {(p : WittVector p A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q)
    {h : ℕ} {s t : ℕ → ℕ} (hs₀ : s 0 = 0)
    (hsh : s h = Finset.univ.sup μ)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (hG : ∀ i ≤ h, H.N i = G.N (t i)) :
    ∃ e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e :=
  exists_isCanonicalDetLineEquiv_of_refines hI F G H (h := h)
    (by rw [hF 0 h.zero_le, hs₀, F.N_zero]) (by rw [hF h le_rfl, hsh, F.N_sup_eq_bot])
    (fun i hi ↦ ⟨_, hF i hi.le⟩) fun i hi ↦ ⟨_, hG i hi.le⟩
example [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : WittVector p A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] (f : ∀ k, A →+* B k) (hB : ∀ k, (p : B k) = 0)
    (hf : (RingHom.pi f).IsVCover)
    (h : ∀ k, 
      letI := (WittVector.map (p := p) (f k)).toAlgebra
      haveI := isReduced_of_perfectRing_of_natCast_eq_zero (hB k)
      ∃ e, IsCanonicalDetLineEquiv (p := p) (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
      (F.baseChange (WittVector p (B k)) (lTensor_subtype_injective_of_eq_span_p hI (B k)))
      (G.baseChange (WittVector p (B k)) (lTensor_subtype_injective_of_eq_span_p hI (B k))) e) :
    ∃ e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  let (k : ι) : Algebra (WittVector p A) (WittVector p (B k)) := (WittVector.map (p := p) (f k)).toAlgebra
  exact exists_isCanonicalDetLineEquiv_of_isVCover hA hI F G hf (fun _ ↦ rfl) _ h
#print axioms exists_isCanonicalDetLineEquiv_of_refines
#print axioms exists_isCanonicalDetLineEquiv_of_isVCover
#print axioms IsCanonicalDetLineEquiv.baseChange
#print axioms IsCanonicalDetLineEquiv.eq
#print axioms RingHom.IsVCover.existsUnique_forall_tmul_one_eq_of_perfectField
#print axioms Ideal.Filtration.exists_adicDet_semilinearMap
#print axioms RingHom.exists_perfectField_comp_eq
open Lean in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mods := [`TauCeti.RingTheory.WittVector.DeterminantLine.Canonical, `TauCeti.RingTheory.RingHom.VCover.PerfectField, `TauCeti.RingTheory.RingHom.VCover.PerfectRefinement, `TauCeti.RingTheory.Flat.Reduced.PerfectField, `TauCeti.RingTheory.Filtration.BaseChange.Defs, `TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no {m}"
    for n in env.header.moduleData[i]!.constNames do
      let ax ← collectAxioms n
      logInfo m!"{n}: {ax}"
