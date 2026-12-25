module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra
public import TauCeti.RingTheory.RingHom.VCover
public import TauCeti.RingTheory.WittVector.Tensor.Product
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RingHom.VCover.PerfectField
import TauCeti.RingTheory.WittVector.Quotient

public section

open Finset Function TensorProduct _root_.WittVector

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section

variable {A : Type*} [CommRing A] {I : Ideal (WittVector p A)}

theorem lTensor_subtype_injective_of_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (S : Type*)
    [CommRing S] [IsReduced S] [Algebra (𝕎 A) (𝕎 S)] : Injective (I.subtype.lTensor (𝕎 S)) := by
  subst hI
  exact lTensor_subtype_span_p_injective_of_isReduced

theorem map_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (S : Type*) [CommRing S]
    [Algebra (𝕎 A) (𝕎 S)] : I.map (algebraMap (𝕎 A) (𝕎 S)) = Ideal.span {(p : 𝕎 S)} := by
  rw [hI, Ideal.map_span, Set.image_singleton, map_natCast]

/-- The isomorphism `W(A) ⧸ p ≃ A`, for a variable ideal. -/
private theorem exists_quotientEquiv [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) :
    ∃ σ : 𝕎 A ⧸ I ≃+* A, ∀ a : 𝕎 A, σ (Ideal.Quotient.mk I a) = a.coeff 0 := by
  subst hI
  exact ⟨quotientPEquivOfNatCastEqZero hA, quotientPEquivOfNatCastEqZero_mk hA⟩

theorem isMaximal_map_of_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (K : Type*) [Field K]
    [CharP K p] [PerfectRing K p] [Algebra (𝕎 A) (𝕎 K)] :
    (I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal :=
  have ⟨σ, _⟩ := exists_quotientEquiv (CharP.cast_eq_zero K p) (map_eq_span_p hI K)
  Ideal.Quotient.maximal_of_isField _ (σ.toMulEquiv.isField (Field.toIsField K))

end

variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q] [Module (WittVector p A) Q]
  {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ''] {μ : κ → ℕ} {ν : κ' → ℕ} {ξ : κ'' → ℕ}

section Value

variable (hI : I = Ideal.span {(p : WittVector p A)}) (F : I.DemazureFiltration μ Q)
  (G : I.DemazureFiltration ν Q)

/-- An element `y` of the determinant line of `G` is the canonical value at `x` -/
private def IsCanonicalValue (x : F.detLine) (y : G.detLine) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra (𝕎 A) (𝕎 K)] (φ : A →+* K)
    (_ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ),
    haveI := isMaximal_map_of_eq_span_p hI K
    G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ y) =
      F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ x)

def IsCanonicalDetLineEquiv (e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine) : Prop :=
  ∀ x, IsCanonicalValue hI F G x (e x)

variable {F G} in
theorem isCanonicalDetLineEquiv_iff {e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine} :
    IsCanonicalDetLineEquiv hI F G e ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      [Algebra (WittVector p A) (𝕎 K)] (φ : A →+* K) (_ : algebraMap (WittVector p A) (𝕎 K) = WittVector.map φ),
      haveI := isMaximal_map_of_eq_span_p hI K
      ∀ x, G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ e x) =
        F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ x) :=
  ⟨fun h K _ _ _ _ φ hφ x ↦ h x K φ hφ, fun h x K _ _ _ _ φ hφ ↦ h K φ hφ x⟩

end Value

namespace IsCanonicalDetLineEquiv

variable {hI : I = Ideal.span {(p : WittVector p A)}} {F : I.DemazureFiltration μ Q}
  {G : I.DemazureFiltration ν Q} {H : I.DemazureFiltration ξ Q}
  {e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine}

variable (hI F) in
protected theorem refl : IsCanonicalDetLineEquiv hI F F (.refl _ _) :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

protected theorem symm (he : IsCanonicalDetLineEquiv hI F G e) :
    IsCanonicalDetLineEquiv hI G F e.symm :=
  fun y K _ _ _ _ φ hφ ↦ by simpa using (he (e.symm y) K φ hφ).symm

protected theorem trans (he : IsCanonicalDetLineEquiv hI F G e)
    {e' : G.detLine ≃ₗ[𝕎 A ⧸ I] H.detLine} (he' : IsCanonicalDetLineEquiv hI G H e') :
    IsCanonicalDetLineEquiv hI F H (e ≪≫ₗ e') :=
  fun x K _ _ _ _ φ hφ ↦ (he' (e x) K φ hφ).trans (he x K φ hφ)

end IsCanonicalDetLineEquiv

/-! ### Refinement -/

private theorem exists_detLineEquiv_of_refinement {A : Type*} [CommRing A] {I : Ideal A}
    {M : Type*} [AddCommGroup M] [Module A M]
    (F : I.DemazureFiltration μ M) {H : I.Filtration M} [H.HasFiniteProjectiveGradedPieces] {h : ℕ}
    {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (hs₀ : s 0 = 0) (hsh : s h = univ.sup μ)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) :
    ∃ e : H.detLine h ≃ₗ[A ⧸ I] F.detLine, ∀ (A' : Type u) [CommRing A'] [Algebra A A']
      [(I.map (algebraMap A A')).IsMaximal] (hI : Injective (I.subtype.lTensor A')) (x),
        F.detLineBaseChangeAdicEquiv hI (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) := by
  have hF₀ := F.N_zero
  have hFh := F.N_sup_eq_bot
  rw [← hsh] at hFh
  suffices H : ∀ k (hk : s h = k) (hFk : F.N k = ⊥),
      ∃ e : H.detLine h ≃ₗ[A ⧸ I] F.toFiltration.detLine k,
      ∀ (A' : Type u) [CommRing A'] [Algebra A A']
      [(I.map (algebraMap A A')).IsMaximal] (hI : Injective (I.subtype.lTensor A')) (x),
        Ideal.Filtration.detLineBaseChangeAdicEquiv hI hF₀ hFk (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) from H _ hsh F.N_sup_eq_bot
  rintro _ rfl _
  exact ⟨Ideal.Filtration.detLineRefineOfEqZero hs hF hs₀, fun A' _ _ _ hI x ↦
    Ideal.Filtration.detLineBaseChangeAdicEquiv_detLineRefineOfEqZero hI h₀ hh hs hs₀ hF x⟩

theorem exists_isCanonicalDetLineEquiv_of_refines (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q)
    [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s t : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (ht : ∀ i < h, t i ≤ t (i + 1)) (hs₀ : s 0 = 0) (ht₀ : t 0 = 0)
    (hsh : s h = univ.sup μ) (hth : t h = univ.sup ν)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (hG : ∀ i ≤ h, H.N i = G.N (t i)) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  have h₀ : H.N 0 = ⊤ := by rw [hF 0 h.zero_le, hs₀, F.N_zero]
  have hh : H.N h = ⊥ := by rw [hF h le_rfl, hsh, F.N_sup_eq_bot]
  obtain ⟨e, he⟩ := exists_detLineEquiv_of_refinement F hs hs₀ hsh hF h₀ hh
  obtain ⟨e', he'⟩ := exists_detLineEquiv_of_refinement G ht ht₀ hth hG h₀ hh
  refine ⟨e.symm ≪≫ₗ e', fun x K _ _ _ _ φ hφ ↦ ?_⟩
  have := isMaximal_map_of_eq_span_p hI K
  refine (he' (𝕎 K) _ (e.symm x)).trans ((he (𝕎 K) _ (e.symm x)).symm.trans ?_)
  rw [LinearEquiv.apply_symm_apply]

/-! ### Base change -/

section Tower

variable {B : Type u} [CommRing B] [Algebra (WittVector p A) (WittVector p B)]
  {J : Ideal (WittVector p B)}
  [Algebra (WittVector p A ⧸ I) (WittVector p B ⧸ J)]
  [IsScalarTower (WittVector p A) (WittVector p A ⧸ I) (WittVector p B ⧸ J)]
  {Q' : Type*} [AddCommGroup Q'] [Module (WittVector p B) Q']
  {f : A →+* B} (hf : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  (hI : I = Ideal.span {(p : WittVector p A)}) (hJ : J = Ideal.span {(p : WittVector p B)})

variable (hB : Injective (I.subtype.lTensor (WittVector p B)))
  {F : I.DemazureFiltration μ Q} {G : I.DemazureFiltration ν Q}
  {ε : WittVector p B ⊗[WittVector p A] Q ≃ₗ[WittVector p B] Q'} {F' : J.DemazureFiltration μ Q'}
  {G' : J.DemazureFiltration ν Q'}
  (hF' : ∀ i ≤ univ.sup μ, ((F.N i).baseChange (WittVector p B)).map ε.toLinearMap = F'.N i)
  (hG' : ∀ i ≤ univ.sup ν, ((G.N i).baseChange (WittVector p B)).map ε.toLinearMap = G'.N i)

include hf hI hJ in
/-- Let `K → L` be a homomorphism of perfect fields, compatible with `A → B`. There is an injective
semilinear map `Φ` which describes the determinant lines at `L` of the base changes of `F` and `G`
to `W(B)` by the determinant lines at `K` of `F` and `G`. -/
private theorem exists_adicDet_map {K L : Type u} [Field K] [CharP K p] [PerfectRing K p] [Field L]
    [CharP L p] [PerfectRing L p] [Algebra (𝕎 A) (𝕎 K)] [Algebra (𝕎 B) (𝕎 L)] {φ : A →+* K}
    {ψ : B →+* L} (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    (hψ : algebraMap (𝕎 B) (𝕎 L) = WittVector.map ψ) (i : K →+* L) (hi : ψ.comp f = i.comp φ)
    [(I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal] [(J.map (algebraMap (𝕎 B) (𝕎 L))).IsMaximal] :
    ∃ (θ : 𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K)) →+* 𝕎 L ⧸ J.map (algebraMap (𝕎 B) (𝕎 L)))
      (Φ : (I.map (algebraMap (𝕎 A) (𝕎 K))).AdicDet (𝕎 K ⊗[𝕎 A] Q) →ₛₗ[θ]
        (J.map (algebraMap (𝕎 B) (𝕎 L))).AdicDet (𝕎 L ⊗[𝕎 B] Q')),
      (∀ a, θ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (WittVector.map i a)) ∧ Injective Φ ∧
      (∀ x, F'.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hJ L)
          (1 ⊗ₜ Ideal.Filtration.detLineBaseChangeEquiv ε hF'
            (fun i _ ↦ F.lTensor_subtype_N_injective hB i) (1 ⊗ₜ x)) =
        Φ (F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ x))) ∧
      ∀ y, G'.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hJ L)
          (1 ⊗ₜ Ideal.Filtration.detLineBaseChangeEquiv ε hG'
            (fun i _ ↦ G.lTensor_subtype_N_injective hB i) (1 ⊗ₜ y)) =
        Φ (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ y)) := by
  let := (WittVector.map (p := p) i).toAlgebra
  let := (WittVector.map (p := p) (i.comp φ)).toAlgebra
  have : IsScalarTower (𝕎 A) (𝕎 K) (𝕎 L) := .of_algebraMap_eq fun a ↦ by
    ext n
    simp [RingHom.algebraMap_toAlgebra, hφ, map_coeff]
  have : IsScalarTower (𝕎 A) (𝕎 B) (𝕎 L) := .of_algebraMap_eq fun a ↦ by
    ext n
    simp [RingHom.algebraMap_toAlgebra, hf, hψ, ← hi, map_coeff]
  -- `W(L)` is flat over the discrete valuation ring `W(K)`, as it has no torsion.
  have : FaithfulSMul (𝕎 K) (𝕎 L) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (map_injective i i.injective)
  let θ := Ideal.quotientMap (I := I.map (algebraMap (𝕎 A) (𝕎 K)))
    (J.map (algebraMap (𝕎 B) (𝕎 L))) (WittVector.map i) (by
      rw [← Ideal.map_le_iff_le_comap, map_eq_span_p hI, map_eq_span_p hJ, Ideal.map_span,
        Set.image_singleton, map_natCast])
  let := θ.toAlgebra
  have : IsScalarTower (𝕎 K) (𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K)))
      (𝕎 L ⧸ J.map (algebraMap (𝕎 B) (𝕎 L))) := .of_algebraMap_eq' rfl
  obtain ⟨Φ, hΦ, h⟩ := Ideal.Filtration.exists_adicDet_semilinearMap (D := 𝕎 L)
    (lTensor_subtype_injective_of_eq_span_p hI K) (hJ.trans (map_eq_span_p hI B).symm) ε
    (lTensor_subtype_injective_of_eq_span_p hJ L)
  exact ⟨θ, Φ, fun _ ↦ rfl, hΦ, h F.N_zero F.N_sup_eq_bot _ hF' F'.N_zero F'.N_sup_eq_bot,
    h G.N_zero G.N_sup_eq_bot _ hG' G'.N_zero G'.N_sup_eq_bot⟩

variable {hI hJ}

include hf in
private theorem IsCanonicalValue.baseChange {x : F.detLine} {y : G.detLine}
    (h : IsCanonicalValue hI F G x y) :
    IsCanonicalValue hJ F' G'
      (Ideal.Filtration.detLineBaseChangeEquiv ε hF'
        (fun i _ ↦ F.lTensor_subtype_N_injective hB i) (1 ⊗ₜ x))
      (Ideal.Filtration.detLineBaseChangeEquiv ε hG'
        (fun i _ ↦ G.lTensor_subtype_N_injective hB i) (1 ⊗ₜ y)) := by
  intro K _ _ _ _ ψ hψ
  let := (WittVector.map (p := p) (ψ.comp f)).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  have := isMaximal_map_of_eq_span_p hJ K
  obtain ⟨θ, Φ, -, -, hF, hG⟩ :=
    exists_adicDet_map hf hI hJ hB hF' hG' (φ := ψ.comp f) rfl hψ (.id K) rfl
  exact (hG y).trans ((congrArg Φ (h K _ rfl)).trans (hF x).symm)

include hf in
theorem IsCanonicalDetLineEquiv.of_isBaseChange {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine}
    (he : IsCanonicalDetLineEquiv hI F G e) {e' : F'.detLine ≃ₗ[𝕎 B ⧸ J] G'.detLine}
    (he' : ∀ x, e' (Ideal.Filtration.detLineBaseChangeEquiv ε hF'
        (fun i _ ↦ F.lTensor_subtype_N_injective hB i) (1 ⊗ₜ x)) =
      Ideal.Filtration.detLineBaseChangeEquiv ε hG'
        (fun i _ ↦ G.lTensor_subtype_N_injective hB i) (1 ⊗ₜ e x)) :
    IsCanonicalDetLineEquiv hJ F' G' e' := by
  intro x' K _ _ _ _ ψ hψ
  obtain ⟨z, rfl⟩ := (Ideal.Filtration.detLineBaseChangeEquiv ε hF' fun i _ ↦
    F.lTensor_subtype_N_injective hB i).surjective x'
  have := isMaximal_map_of_eq_span_p hJ K
  -- The condition on `x'` is additive and semilinear, so it suffices to consider `x' = 1 ⊗ x`.
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
  | tmul b x =>
    have h := (he x).baseChange hf (hJ := hJ) hB hF' hG' K ψ hψ
    rw [← he'] at h
    rw [← mul_one b, ← smul_eq_mul, ← smul_tmul']
    simp only [map_smul, Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul]
    exact congrArg _ h

end Tower

theorem IsCanonicalDetLineEquiv.baseChange {hI : I = Ideal.span {(p : 𝕎 A)}}
    {F : I.DemazureFiltration μ Q} {G : I.DemazureFiltration ν Q}
    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    {B : Type u} [CommRing B] [Algebra (𝕎 A) (𝕎 B)] {f : A →+* B}
    (hf : algebraMap (𝕎 A) (𝕎 B) = WittVector.map f)
    (hB : Injective (I.subtype.lTensor (𝕎 B))) :
    IsCanonicalDetLineEquiv (map_eq_span_p hI B) (F.baseChange (𝕎 B) hB) (G.baseChange (𝕎 B) hB)
      ((F.detLineBaseChangeEquiv (𝕎 B) hB).symm ≪≫ₗ
        e.baseChange (𝕎 A ⧸ I) (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) _ _ ≪≫ₗ
          G.detLineBaseChangeEquiv (𝕎 B) hB) := by
  refine he.of_isBaseChange hf hB (ε := .refl _ _) (F' := F.baseChange (𝕎 B) hB)
    (G' := G.baseChange (𝕎 B) hB) (by simp) (by simp) fun x ↦ ?_
  rw [← F.detLineBaseChangeEquiv_apply, ← G.detLineBaseChangeEquiv_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul]

/-! ### Uniqueness -/

section Points

variable [PerfectRing A p] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]

omit [CharP K p] [PerfectRing K p] in
/-- A homomorphism from `W(A) ⧸ p` comes from a homomorphism from `A`. -/
private theorem exists_ringHom_forall_apply_mk (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : WittVector p A)}) (ψ : WittVector p A ⧸ I →+* K) :
    ∃ φ : A →+* K, ∀ a, ψ (Ideal.Quotient.mk I a) = φ (a.coeff 0) := by
  obtain ⟨σ, hσ⟩ := exists_quotientEquiv hA hI
  exact ⟨ψ.comp σ.symm, fun a ↦ by simp [← hσ]⟩

omit [PerfectRing A p] in
private theorem exists_algEquiv [Algebra (WittVector p A) (WittVector p K)]
    [Algebra (WittVector p A ⧸ I) K] (hI : I = Ideal.span {(p : WittVector p A)}) {φ : A →+* K}
    (hφ : algebraMap (WittVector p A) (WittVector p K) = WittVector.map φ)
    (hK : ∀ a, algebraMap (WittVector p A ⧸ I) K (Ideal.Quotient.mk I a) = φ (a.coeff 0)) :
    ∃ ρ : (𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K))) ≃ₐ[𝕎 A ⧸ I] K,
      ∀ a, ρ (Ideal.Quotient.mk _ a) = a.coeff 0 := by
  obtain ⟨ρ, hρ⟩ := exists_quotientEquiv (CharP.cast_eq_zero K p) (map_eq_span_p hI K)
  refine ⟨AlgEquiv.ofCommutes ρ fun a ↦ ?_, hρ⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [hK, Ideal.Quotient.algebraMap_quotient_map_quotient, hρ, hφ, map_coeff]

end Points

section Unique

variable {hI : I = Ideal.span {(p : WittVector p A)}} {F : I.DemazureFiltration μ Q}
  {G : I.DemazureFiltration ν Q}

private theorem IsCanonicalValue.unique [PerfectRing A p] (hA : (p : A) = 0) {x : F.detLine}
    {y y' : G.detLine} (h : IsCanonicalValue hI F G x y) (h' : IsCanonicalValue hI F G x y') :
    y = y' := by
  obtain ⟨σ, -⟩ := exists_quotientEquiv hA hI
  have := σ.symm.toMulEquiv.perfectRing p
  have hA' : (p : 𝕎 A ⧸ I) = 0 := by simpa [hA] using (map_natCast σ.symm p).symm
  have := isReduced_of_perfectRing_of_natCast_eq_zero (p := p) hA'
  refine Module.Flat.eq_of_forall_perfectField_one_tmul_eq p hA' fun K _ _ _ _ ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_ringHom_forall_apply_mk hA hI (algebraMap (𝕎 A ⧸ I) K)
  let := (WittVector.map (p := p) φ).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  obtain ⟨ρ, -⟩ := exists_algEquiv hI rfl hφ
  simpa using congrArg (ρ.toLinearMap.rTensor G.detLine) <|
    (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)).injective
      ((h K φ rfl).trans (h' K φ rfl).symm)

theorem IsCanonicalDetLineEquiv.eq [PerfectRing A p] (hA : (p : A) = 0)
    {e e' : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    (he' : IsCanonicalDetLineEquiv hI F G e') : e = e' :=
  LinearEquiv.ext fun x ↦ (he x).unique hA (he' x)

private theorem exists_isCanonicalDetLineEquiv_of_forall_exists [PerfectRing A p]
    (hA : (p : A) = 0) (h : ∀ x, ∃ y, IsCanonicalValue hI F G x y)
    (h' : ∀ y, ∃ x, IsCanonicalValue hI G F y x) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  choose g hg using h
  choose g' hg' using h'
  refine ⟨
    { toFun := g
      map_add' x y := (hg (x + y)).unique hA fun K _ _ _ _ φ hφ ↦ by
        simp only [tmul_add, map_add, hg x K φ hφ, hg y K φ hφ]
      map_smul' c x := (hg (c • x)).unique hA fun K _ _ _ _ φ hφ ↦ by
        have := isMaximal_map_of_eq_span_p hI K
        simp only [Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul, RingHom.id_apply]
        exact congrArg _ (hg x K φ hφ)
      invFun := g'
      left_inv x := (hg' (g x)).unique hA fun K _ _ _ _ φ hφ ↦ (hg x K φ hφ).symm
      right_inv y := (hg (g' y)).unique hA fun K _ _ _ _ φ hφ ↦ (hg' y K φ hφ).symm }, hg⟩

end Unique

/-! ### Descent -/

section Descent

variable {B : Type u} [CommRing B] [PerfectRing B p] [Algebra (WittVector p A) (WittVector p B)]
  {f : A →+* B} (hf : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  (hB : (p : B) = 0) {hI : I = Ideal.span {(p : WittVector p A)}} {F : I.DemazureFiltration μ Q}
  {G : I.DemazureFiltration ν Q}

include hf hB in
private theorem rTensor_eq_of_isCanonicalValue {hinj : Injective (I.subtype.lTensor (𝕎 B))}
    {K : Type u} [Field K] [CharP K p]
    [PerfectRing K p] [Algebra (𝕎 A ⧸ I) K] [Algebra (𝕎 A) (𝕎 K)] {φ : A →+* K}
    (hK : ∀ a, algebraMap (𝕎 A ⧸ I) K (Ideal.Quotient.mk I a) = φ (a.coeff 0))
    (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    [(I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal]
    {ρ : (𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K))) ≃ₐ[𝕎 A ⧸ I] K}
    (hρ : ∀ a, ρ (Ideal.Quotient.mk _ a) = a.coeff 0)
    (ψ : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) →ₐ[𝕎 A ⧸ I] K) {x : F.detLine}
    {z : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) ⊗[𝕎 A ⧸ I] G.detLine}
    (h : IsCanonicalValue (map_eq_span_p hI B) (F.baseChange (𝕎 B) hinj) (G.baseChange (𝕎 B) hinj)
      (F.detLineBaseChangeEquiv (𝕎 B) hinj (1 ⊗ₜ x)) (G.detLineBaseChangeEquiv (𝕎 B) hinj z)) :
    ψ.toLinearMap.rTensor _ z = ρ.toLinearMap.rTensor _
      ((G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)).symm
        (F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ x))) := by
  obtain ⟨φ', hφ'⟩ := exists_ringHom_forall_apply_mk hB (map_eq_span_p hI B) ψ.toRingHom
  let := (WittVector.map (p := p) φ').toAlgebra
  have := isMaximal_map_of_eq_span_p (map_eq_span_p hI B) K
  have hcomp : φ'.comp f = (RingHom.id K).comp φ := RingHom.ext fun a ↦ by
    have h₁ : (algebraMap (𝕎 A) (𝕎 B) (teichmuller p a)).coeff 0 = f a := by
      rw [hf, map_teichmuller, teichmuller_coeff_zero]
    have h₂ := hφ' (algebraMap (𝕎 A) (𝕎 B) (teichmuller p a))
    have h₃ := hK (teichmuller p a)
    rw [h₁, ← Ideal.Quotient.algebraMap_quotient_map_quotient] at h₂
    rw [teichmuller_coeff_zero] at h₃
    exact h₂.symm.trans ((ψ.commutes _).trans h₃)
  obtain ⟨θ, Φ, hθ, hΦ, hF, hG⟩ := exists_adicDet_map hf hI (map_eq_span_p hI B) hinj
    (ε := .refl _ _) (F := F) (G := G) (F' := F.baseChange (𝕎 B) hinj)
    (G' := G.baseChange (𝕎 B) hinj) (by simp) (by simp) hφ rfl (.id K) hcomp
  simp only [← F.detLineBaseChangeEquiv_apply, ← G.detLineBaseChangeEquiv_apply] at hF hG
  have hθ' (b : 𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) :
      algebraMap _ (𝕎 K ⧸ (I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 K))) b =
        θ (ρ.symm (ψ b)) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb : ρ.symm (ψ (Ideal.Quotient.mk _ b)) =
        Ideal.Quotient.mk _ (WittVector.map φ' b) := by
      rw [AlgEquiv.symm_apply_eq, hρ, map_coeff]
      exact hφ' b
    rw [hb, hθ, Ideal.Quotient.algebraMap_quotient_map_quotient, WittVector.map_id]
    rfl
  have hz (z : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) ⊗[𝕎 A ⧸ I] G.detLine) :
      (G.baseChange (𝕎 B) hinj).detLineBaseChangeAdicEquiv
          (lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) K)
          (1 ⊗ₜ G.detLineBaseChangeEquiv (𝕎 B) hinj z) =
        Φ (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (ρ.symm.toLinearMap.rTensor _ (ψ.toLinearMap.rTensor _ z))) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
    | tmul b y =>
      have hy : ρ.symm.toLinearMap.rTensor G.detLine (ψ.toLinearMap.rTensor _ (b ⊗ₜ y)) =
          ρ.symm (ψ b) • (1 ⊗ₜ y) := by simp [smul_tmul']
      rw [hy, ← mul_one b, ← smul_eq_mul, ← smul_tmul', map_smul,
        Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul, map_smul, Φ.map_smulₛₗ, hG, hθ',
        smul_eq_mul, mul_one]
  have h' := (hz z).symm.trans ((h K φ' rfl).trans (hF x))
  rw [← hΦ h', LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply]
  simp

/-- v-cover -/
private theorem isVCover_pi_algebraMap_quotient [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) {ι : Type} {B : ι → Type u} [∀ k, CommRing (B k)]
    [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)
    [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k)) :
    (RingHom.pi fun k ↦ algebraMap (𝕎 A ⧸ I)
      (𝕎 (B k) ⧸ I.map (algebraMap (𝕎 A) (𝕎 (B k))))).IsVCover := by
  have hB (k : ι) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  obtain ⟨σ, hσ⟩ := exists_quotientEquiv hA hI
  choose τ hτ using fun k ↦ exists_quotientEquiv (hB k) (map_eq_span_p hI (B k))
  have h : (RingHom.pi fun k ↦ algebraMap (𝕎 A ⧸ I)
      (𝕎 (B k) ⧸ I.map (algebraMap (𝕎 A) (𝕎 (B k))))) =
      ((RingEquiv.piCongrRight τ).symm.toRingHom.comp (RingHom.pi f)).comp σ.toRingHom := by
    refine RingHom.ext fun a ↦ funext fun k ↦ (τ k).injective ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp [hσ, hτ, Ideal.Quotient.algebraMap_quotient_map_quotient, halg, map_coeff]
  rw [h]
  exact (RingHom.IsVCover.of_bijective σ.bijective).comp
    (hf.comp (.of_bijective (RingEquiv.bijective _)))

private theorem exists_isCanonicalValue_of_isVCover [PerfectRing A p] (hA : (p : A) = 0)
    {ι : Type} [_root_.Finite ι] {B : ι → Type u} [∀ k, CommRing (B k)]
    [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)
    [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k))
    (hinj : ∀ k, Injective (I.subtype.lTensor (𝕎 (B k)))) {x : F.detLine}
    (h : ∀ k, ∃ y, IsCanonicalValue (map_eq_span_p hI (B k)) (F.baseChange (𝕎 (B k)) (hinj k))
      (G.baseChange (𝕎 (B k)) (hinj k))
      (F.detLineBaseChangeEquiv (𝕎 (B k)) (hinj k) (1 ⊗ₜ x)) y) :
    ∃ y, IsCanonicalValue hI F G x y := by
  have hB (k : ι) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  obtain ⟨σ, -⟩ := exists_quotientEquiv hA hI
  have := σ.symm.toMulEquiv.perfectRing p
  have hA' : (p : 𝕎 A ⧸ I) = 0 := by simpa [hA] using (map_natCast σ.symm p).symm
  choose τ hτ using fun k ↦ exists_quotientEquiv (hB k) (map_eq_span_p hI (B k))
  have (k : ι) := (τ k).symm.toMulEquiv.perfectRing p
  choose y hy using h
  choose z hz using fun k ↦ (G.detLineBaseChangeEquiv (𝕎 (B k)) (hinj k)).surjective (y k)
  obtain ⟨y₀, hy₀, -⟩ := (isVCover_pi_algebraMap_quotient hA hI hf halg)
    |>.existsUnique_forall_tmul_one_eq_of_perfectField p hA' (P := G.detLine)
      (fun k ↦ TensorProduct.comm _ _ _ (z k)) fun k l K _ _ _ _ g g' ↦ by
    obtain ⟨φ, hφ⟩ := exists_ringHom_forall_apply_mk hA hI (algebraMap (𝕎 A ⧸ I) K)
    let := (WittVector.map (p := p) φ).toAlgebra
    have := isMaximal_map_of_eq_span_p hI K
    obtain ⟨ρ, hρ⟩ := exists_algEquiv hI rfl hφ
    have hk := rTensor_eq_of_isCanonicalValue (hI := hI) (halg k) (hB k) hφ rfl hρ g (hz k ▸ hy k)
    have hl := rTensor_eq_of_isCanonicalValue (hI := hI) (halg l) (hB l) hφ rfl hρ g' (hz l ▸ hy l)
    rw [LinearMap.lTensor_comm, LinearMap.lTensor_comm, hk, hl]
  refine ⟨y₀, fun K _ _ _ _ φ hφ ↦ ?_⟩
  obtain ⟨k, L, _, _, _, i, ψ, hi⟩ := hf.exists_perfectField_comp_eq p φ
  let := (WittVector.map (p := p) ψ).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  have := isMaximal_map_of_eq_span_p (map_eq_span_p hI (B k)) L
  obtain ⟨θ, Φ, -, hΦ, hF, hG⟩ := exists_adicDet_map (halg k) hI (map_eq_span_p hI (B k)) (hinj k)
    (ε := .refl _ _) (F := F) (G := G) (F' := F.baseChange (𝕎 (B k)) (hinj k))
    (G' := G.baseChange (𝕎 (B k)) (hinj k)) (by simp) (by simp) hφ rfl i hi
  simp only [← F.detLineBaseChangeEquiv_apply, ← G.detLineBaseChangeEquiv_apply] at hF hG
  have hk : 1 ⊗ₜ y₀ = z k := (TensorProduct.comm _ _ _).injective (hy₀ k)
  have := hy k L ψ rfl
  rw [← hz k, ← hk] at this
  exact hΦ ((hG y₀).symm.trans (this.trans (hF x)))

end Descent

theorem exists_isCanonicalDetLineEquiv_of_isVCover [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k))
    (hinj : ∀ k, Injective (I.subtype.lTensor (𝕎 (B k))))
    (h : ∀ k, ∃ e, IsCanonicalDetLineEquiv (map_eq_span_p hI (B k))
      (F.baseChange (𝕎 (B k)) (hinj k)) (G.baseChange (𝕎 (B k)) (hinj k)) e) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  choose e he using h
  exact exists_isCanonicalDetLineEquiv_of_forall_exists hA
    (fun x ↦ exists_isCanonicalValue_of_isVCover hA hf halg hinj fun k ↦ ⟨_, he k _⟩)
    fun y ↦ exists_isCanonicalValue_of_isVCover hA hf halg hinj fun k ↦ ⟨_, (he k).symm _⟩

end TauCeti.WittVector
