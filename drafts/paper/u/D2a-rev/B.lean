import TauCeti.RingTheory.WittVector.DeterminantLine.Canonical
import TauCeti.RingTheory.RingHom.VCover.PerfectField
import TauCeti.RingTheory.RingHom.VCover.IsPRadical
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Pi
import TauCeti.LinearAlgebra.TensorProduct.Submodule
open Finset Function TensorProduct
universe u

-- (a) monotonicity of s and t is not needed
theorem mono_choice {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
   {κ : Type*} [Fintype κ] {μ : κ → ℕ} (F : I.DemazureFiltration μ M) (H : I.Filtration M) {h : ℕ} (hh0 : h ≠ 0)
   (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) (hF : ∀ i ≤ h, ∃ j, H.N i = F.N j) :
   ∃ s : ℕ → ℕ, (∀ i < h, s i ≤ s (i + 1)) ∧ s 0 = 0 ∧ s h = univ.sup μ ∧
     ∀ i ≤ h, H.N i = F.N (s i) := by
  choose! j hj using hF
  let m (i : ℕ) : ℕ := min ((range (i + 1)).sup j) (univ.sup μ)
  have hm : ∀ i ≤ h, H.N i = F.N (m i) := fun i hi ↦ by
    apply le_antisymm
    · obtain ⟨a, ha, h'⟩ := exists_mem_eq_sup (range (i + 1)) (by simp) j
      obtain hc | hc := le_total ((range (i + 1)).sup j) (univ.sup μ)
      · simp only [m, min_eq_left hc, h']
        have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
        rw [← hj a (hai.trans hi)]
        exact H.antitone hai
      · have h2 := F.antitone (h' ▸ hc)
        have hai : a ≤ i := by simpa [Nat.lt_succ_iff] using ha
        simp only [m, min_eq_right hc]
        rw [F.N_sup_eq_bot] at h2 ⊢
        exact (H.antitone hai).trans ((hj a (hai.trans hi)).le.trans h2)
    · obtain hc | hc := le_total ((range (i + 1)).sup j) (univ.sup μ)
      · simp only [m, min_eq_left hc]
        rw [hj i hi]
        exact F.antitone (le_sup (f := j) (by simp))
      · simp only [m, min_eq_right hc, F.N_sup_eq_bot, bot_le]
  refine ⟨fun i ↦ if i = 0 then 0 else if i = h then univ.sup μ else m i, ?_, by simp, ?_, ?_⟩
  · intro i hi
    have h1 : m i ≤ m (i + 1) :=
      min_le_min_right _ (sup_mono (range_mono (by omega)))
    have h2 : m i ≤ univ.sup μ := min_le_right _ _
    simp only [hi.ne, ite_false, Nat.succ_ne_zero]
    split_ifs <;> omega
  · simp [hh0]
  · intro i hi
    dsimp only
    split_ifs with h1 h2
    · rw [h1, h₀, F.N_zero]
    · rw [h2, hh, F.N_sup_eq_bot]
    · exact hm i hi

variable (p : ℕ) [Fact p.Prime]
open TauCeti.WittVector in
theorem refines' {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q]
  [Module (WittVector p A) Q] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}
    (hI : I = Ideal.span {(p : WittVector p A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q)
    {h : ℕ} (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) (hF : ∀ i ≤ h, ∃ j, H.N i = F.N j)
    (hG : ∀ i ≤ h, ∃ j, H.N i = G.N j) :
    ∃ e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  have hh' : H.N (h + 1) = ⊥ := eq_bot_iff.2 (hh ▸ H.mono h)
  obtain ⟨s, hs, hs₀, hsh, hF⟩ := mono_choice F H h.succ_ne_zero h₀ hh' fun i hi ↦ by
    obtain rfl | hi := hi.eq_or_lt
    · exact ⟨_, hh'.trans F.N_sup_eq_bot.symm⟩
    · exact hF i (Nat.lt_succ_iff.1 hi)
  obtain ⟨t, ht, ht₀, hth, hG⟩ := mono_choice G H h.succ_ne_zero h₀ hh' fun i hi ↦ by
    obtain rfl | hi := hi.eq_or_lt
    · exact ⟨_, hh'.trans G.N_sup_eq_bot.symm⟩
    · exact hG i (Nat.lt_succ_iff.1 hi)
  exact exists_isCanonicalDetLineEquiv_of_refines hI F G H hs ht hs₀ ht₀ hsh hth hF hG
#print axioms refines'

theorem exP {C : Type u} [CommRing C] (hC : (p : C) = 0) : ∃ (C' : Type u) (_ : CommRing C')
   (_ : PerfectRing C' p) (j : C →+* C'), IsPRadical j p := by
  cases subsingleton_or_nontrivial C
  · exact ⟨C, _, ⟨injective_of_subsingleton _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩, .id C,
      ⟨fun x ↦ ⟨0, x, Subsingleton.elim _ _⟩, fun x _ ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _⟩⟩
  · have : CharP C p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hC
    exact ⟨PerfectClosure C p, inferInstance, inferInstance, PerfectClosure.of C p, inferInstance⟩

theorem pi_perf {A : Type u} [CommRing A] {ι : Type} [_root_.Finite ι] {B C : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, CommRing (C k)] {f : ∀ k, A →+* B k}
    (hB : (RingHom.pi f).IsVCover) (j : ∀ k, B k →+* C k) [∀ k, IsPRadical (j k) p] :
    (RingHom.pi fun k ↦ (j k).comp (f k)).IsVCover := by
  have := IsPRadical.pi j p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact hB.comp (RingHom.IsVCover.of_isPRadical (RingHom.pi fun k ↦ (j k).comp (Pi.evalRingHom B k)) p)

-- (c) descent for reduced B k
theorem desc_reduced {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, IsReduced (B k)] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ (k l : ι) (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra A K]
      (g : B k →ₐ[A] K) (g' : B l →ₐ[A] K),
      g.toLinearMap.lTensor P (t k) = g'.toLinearMap.lTensor P (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  have h₀ (k) : (p : B k) = 0 := by rw [← map_natCast (algebraMap A (B k)), hA, map_zero]
  choose C i₁ i₂ j hj using fun k ↦ exP p (h₀ k)
  have hinj (k) : Injective (j k) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' := (hj k).ker_le' hx
    rw [pNilradical_eq_nilradical (Fact.out : p.Prime).one_lt] at hx'
    exact IsReduced.eq_zero _ hx'
  let (k : ι) : Algebra A (C k) := ((j k).comp (algebraMap A (B k))).toAlgebra
  let j' (k : ι) : B k →ₐ[A] C k := { j k with commutes' := fun _ ↦ rfl }
  have hinj' (k : ι) : Injective ((j' k).toLinearMap.lTensor P) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (hinj k)
  refine (existsUnique_congr fun x ↦ forall_congr' fun k ↦ ?_).1
    ((pi_perf p hB j).existsUnique_forall_tmul_one_eq_of_perfectField p hA (P := P)
      (fun k ↦ (j' k).toLinearMap.lTensor P (t k)) fun k l K _ _ _ _ g g' ↦ ?_)
  · rw [← (hinj' k).eq_iff]; simp
  · rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact ht k l K (g.comp (j' k)) (g'.comp (j' l))
#print axioms desc_reduced

open TauCeti.WittVector TensorProduct in
theorem vcover' {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q]
  [Module (WittVector p A) Q] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}
    [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : WittVector p A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) [∀ k, Algebra (WittVector p A) (WittVector p (B k))]
    (halg : ∀ k, algebraMap (WittVector p A) (WittVector p (B k)) = WittVector.map (f k))
    (hinj : ∀ k, Injective (I.subtype.lTensor (WittVector p (B k))))
    (h : ∀ k, ∃ e, IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
      (F.baseChange (WittVector p (B k)) (hinj k)) (G.baseChange (WittVector p (B k)) (hinj k)) e) :
    ∃ e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  have h₀ (k) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  choose C i₁ i₂ j hj using fun k ↦ exP p (h₀ k)
  have h₁ (k) : (p : C k) = 0 := by rw [← map_natCast (j k), h₀, map_zero]
  have (k : ι) : IsReduced (C k) := TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero (h₁ k)
  let (k : ι) : Algebra (WittVector p A) (WittVector p (C k)) :=
    (WittVector.map ((j k).comp (f k))).toAlgebra
  let (k : ι) : Algebra (WittVector p (B k)) (WittVector p (C k)) := (WittVector.map (j k)).toAlgebra
  have (k : ι) : IsScalarTower (WittVector p A) (WittVector p (B k)) (WittVector p (C k)) :=
    .of_algebraMap_eq fun a ↦ by
      ext n
      simp [RingHom.algebraMap_toAlgebra, halg, WittVector.map_coeff]
  refine exists_isCanonicalDetLineEquiv_of_isVCover hA hI F G (pi_perf p hf j) (fun _ ↦ rfl)
    (fun k ↦ lTensor_subtype_injective_of_eq_span_p hI (C k)) fun k ↦ ?_
  obtain ⟨e, he⟩ := h k
  have hJ : I.map (algebraMap (WittVector p A) (WittVector p (C k))) = Ideal.span {(p : WittVector p (C k))} := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast]
  have hIB : I.map (algebraMap (WittVector p A) (WittVector p (B k))) = Ideal.span {(p : WittVector p (B k))} := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast]
  let ε := AlgebraTensorModule.cancelBaseChange (WittVector p A) (WittVector p (B k)) (WittVector p (C k)) (WittVector p (C k)) Q
  let θ : (WittVector p (B k) ⧸ I.map (algebraMap (WittVector p A) (WittVector p (B k)))) →+*
     (WittVector p (C k) ⧸ I.map (algebraMap (WittVector p A) (WittVector p (C k)))) :=
     Ideal.quotientMap _ (algebraMap (WittVector p (B k)) (WittVector p (C k))) (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← IsScalarTower.algebraMap_eq])
  let := θ.toAlgebra
  have : IsScalarTower (WittVector p (B k)) (WittVector p (B k) ⧸ I.map (algebraMap (WittVector p A) (WittVector p (B k))))
     (WittVector p (C k) ⧸ I.map (algebraMap (WittVector p A) (WittVector p (C k)))) := .of_algebraMap_eq' rfl
  have hBC := lTensor_subtype_injective_of_eq_span_p hIB (C k)
  have hF' (i) (_ : i ≤ univ.sup μ) : (((F.baseChange (WittVector p (B k)) (hinj k)).N i).baseChange (WittVector p (C k))).map ε.toLinearMap =
     (F.baseChange (WittVector p (C k)) (lTensor_subtype_injective_of_eq_span_p hI (C k))).N i := by
    simpa using Submodule.map_baseChange_baseChange (LinearEquiv.refl _ _).toLinearMap ε.toLinearMap (LinearEquiv.refl _ _).toLinearMap (by simp [ε]) (F.N i)
  have hG' (i) (_ : i ≤ univ.sup ν) : (((G.baseChange (WittVector p (B k)) (hinj k)).N i).baseChange (WittVector p (C k))).map ε.toLinearMap =
     (G.baseChange (WittVector p (C k)) (lTensor_subtype_injective_of_eq_span_p hI (C k))).N i := by
    simpa using Submodule.map_baseChange_baseChange (LinearEquiv.refl _ _).toLinearMap ε.toLinearMap (LinearEquiv.refl _ _).toLinearMap (by simp [ε]) (G.N i)
  let bF := Ideal.Filtration.detLineBaseChangeEquiv ε hF' fun i _ ↦ (F.baseChange (WittVector p (B k)) (hinj k)).lTensor_subtype_N_injective hBC i
  let bG := Ideal.Filtration.detLineBaseChangeEquiv ε hG' fun i _ ↦ (G.baseChange (WittVector p (B k)) (hinj k)).lTensor_subtype_N_injective hBC i
  exact ⟨bF.symm ≪≫ₗ e.baseChange _ _ _ _ ≪≫ₗ bG, he.of_forall_detLineBaseChangeEquiv (f := j k) rfl hBC hF' hG'
    fun x ↦ by
      change bG (e.baseChange _ _ _ _ (bF.symm (bF _))) = _
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul]⟩
#print axioms vcover'
