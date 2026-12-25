module
public import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import TauCeti.RingTheory.Filtration.BaseChange
import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule

public section

open Function Module TauCeti TensorProduct

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]

namespace Filtration

variable (F : I.Filtration M) (A' : Type*) [CommRing A'] [Algebra A A']

/-- base change -/
@[expose, simps]
noncomputable def baseChange : (I.map (algebraMap A A')).Filtration (A' ⊗[A] M) where
  N i := (F.N i).baseChange A'
  mono i := Submodule.baseChange_mono A' (F.mono i)
  smul_le i := by
    rw [← Submodule.baseChange_smul]
    exact Submodule.baseChange_mono A' (F.smul_le i)

variable [F.HasFiniteProjectiveGradedPieces] {F A'} {h : ℕ}
  (hI : Injective (I.subtype.lTensor A')) (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥)

include hI h₀ in
theorem lTensor_subtype_N_injective' (i : ℕ) : Injective ((F.N i).subtype.lTensor A') :=
  F.lTensor_subtype_N_injective hI h₀ i fun j _ ↦
    HasFiniteProjectiveGradedPieces.projective_reducedSubquotient_succ j

include hI h₀ in
theorem hasFiniteProjectiveGradedPieces_baseChange :
    (F.baseChange A').HasFiniteProjectiveGradedPieces :=
  .baseChange (.refl A' _) (lTensor_subtype_N_injective' hI h₀) fun _ ↦ by simp

variable [(I.map (algebraMap A A')).IsMaximal]

/-- main -/
noncomputable def detLineBaseChangeAdicEquiv :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine h ≃ₗ[A' ⧸ I.map (algebraMap A A')]
      (I.map (algebraMap A A')).AdicDet (A' ⊗[A] M) :=
  haveI := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  detLineBaseChangeEquiv (G := F.baseChange A') (.refl A' _) (fun _ _ ↦ by simp)
      (fun i _ ↦ lTensor_subtype_N_injective' hI h₀ i) ≪≫ₗ
    (F.baseChange A').detLineAdicEquiv (by simp [h₀]) (by simp [hh])

theorem detLineAdicEquiv_detLineBaseChangeEquiv {M' : Type*} [AddCommGroup M'] [Module A' M']
    (e : A' ⊗[A] M ≃ₗ[A'] M') {G : (I.map (algebraMap A A')).Filtration M'}
    [G.HasFiniteProjectiveGradedPieces]
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (x : (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine h) :
    G.detLineAdicEquiv (h := h) (by simp [← hG 0 h.zero_le, h₀]) (by simp [← hG h le_rfl, hh])
        (detLineBaseChangeEquiv e hG (fun i _ ↦ lTensor_subtype_N_injective' hI h₀ i) x) =
      (I.map (algebraMap A A')).adicDetCongr e (detLineBaseChangeAdicEquiv hI h₀ hh x) := by
  have := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    rw [← mul_one r, ← smul_eq_mul, ← smul_tmul']
    simp only [map_smul]
    rw [detLineBaseChangeAdicEquiv, LinearEquiv.trans_apply, ← detLineAdicEquiv_detLineCongr e
      (G := G) _ _ (by simpa using hG), detLineCongr_baseChange (.refl A' _) e (.refl A M) e
      (fun _ ↦ rfl) (F₁ := F) (by simp) _
      (fun i _ ↦ lTensor_subtype_N_injective' hI h₀ i) _ _ hG]
    · simp
    · exact fun i _ ↦ lTensor_subtype_N_injective' hI h₀ i

theorem detLineBaseChangeAdicEquiv_detLineRefineOfEqZero {G : I.Filtration M}
    [G.HasFiniteProjectiveGradedPieces] {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hs₀ : s 0 = 0) (hF : ∀ i ≤ h, F.N i = G.N (s i)) (x : F.detLine h) :
    detLineBaseChangeAdicEquiv (F := G) (h := s h) hI (by rw [← hs₀, ← hF 0 h.zero_le, h₀])
        (by rw [← hF h le_rfl, hh]) (1 ⊗ₜ detLineRefineOfEqZero hs hF hs₀ x) =
      detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) := by
  have hG₀ : G.N 0 = ⊤ := by rw [← hs₀, ← hF 0 h.zero_le, h₀]
  have := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  have := hasFiniteProjectiveGradedPieces_baseChange (F := G) hI hG₀
  have hF' : ∀ i ≤ h, (F.baseChange A').N i = (G.baseChange A').N (s i) :=
    fun i hi ↦ by simp [hF i hi]
  rw [detLineBaseChangeAdicEquiv, detLineBaseChangeAdicEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, ← detLineRefineOfEqZero_baseChange _ hs hF hF' hs₀]
  exact detLineAdicEquiv_detLineRefineOfEqZero _ _ hs hs₀ hF' _

section Tower

variable {B : Type*} [CommRing B] [Algebra A B] {J : Ideal B} [Algebra (A ⧸ I) (B ⧸ J)]
  [IsScalarTower A (A ⧸ I) (B ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module B M']
  {D : Type*} [CommRing D] [Algebra A D] [Algebra B D] [IsScalarTower A B D]
  [Algebra A' D] [IsScalarTower A A' D] [Module.Flat A' D]
  [(J.map (algebraMap B D)).IsMaximal]
  [Algebra (A' ⧸ I.map (algebraMap A A')) (D ⧸ J.map (algebraMap B D))]
  [IsScalarTower A' (A' ⧸ I.map (algebraMap A A')) (D ⧸ J.map (algebraMap B D))]

omit [F.HasFiniteProjectiveGradedPieces] in
theorem exists_adicDet_semilinearMap (hJ : J = I.map (algebraMap A B)) (e : B ⊗[A] M ≃ₗ[B] M')
    (hD : Injective (J.subtype.lTensor D)) :
    ∃ Φ : (I.map (algebraMap A A')).AdicDet (A' ⊗[A] M) →ₛₗ[algebraMap
        (A' ⧸ I.map (algebraMap A A')) (D ⧸ J.map (algebraMap B D))]
        (J.map (algebraMap B D)).AdicDet (D ⊗[B] M'), Injective Φ ∧
      ∀ {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤)
        (hh : F.N h = ⊥) {G : J.Filtration M'} [G.HasFiniteProjectiveGradedPieces]
        (hinj : ∀ i < h, Injective ((F.N i).subtype.lTensor B))
        (hG : ∀ i ≤ h, ((F.N i).baseChange B).map e.toLinearMap = G.N i) (x : F.detLine h),
        detLineBaseChangeAdicEquiv (F := G) (h := h) hD (by simp [← hG 0 h.zero_le, h₀])
          (by simp [← hG h le_rfl, hh]) (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
        Φ (detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x)) := by
  have hJ' : J.map (algebraMap B D) = (I.map (algebraMap A A')).map (algebraMap A' D) := by
    rw [hJ, Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  let e' : D ⊗[A'] (A' ⊗[A] M) ≃ₗ[D] D ⊗[B] M' :=
    AlgebraTensorModule.cancelBaseChange A A' D D M ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange A B D D M).symm ≪≫ₗ e.baseChange B D _ _
  have he' (m : M) : e' (1 ⊗ₜ (1 ⊗ₜ m)) = 1 ⊗ₜ e (1 ⊗ₜ m) := by simp [e']
  let : Algebra (A ⧸ I) (D ⧸ J.map (algebraMap B D)) := Algebra.compHom _
    (algebraMap (B ⧸ J) (D ⧸ J.map (algebraMap B D))|>.comp (algebraMap (A ⧸ I) (B ⧸ J)))
  have : IsScalarTower (A ⧸ I) (B ⧸ J) (D ⧸ J.map (algebraMap B D)) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (B ⧸ J) (D ⧸ J.map (algebraMap B D)) := .to₁₃₄ A B _ _
  have : IsScalarTower A (A ⧸ I) (D ⧸ J.map (algebraMap B D)) := .to₁₂₄ A _ (B ⧸ J) _
  refine ⟨{ toFun x := adicDetBaseChangeEquiv hJ' e' (1 ⊗ₜ x)
            map_add' x y := by rw [tmul_add, map_add]
            map_smul' r x := by
              rw [tmul_smul, ← algebraMap_smul (D ⧸ J.map (algebraMap B D)) r, map_smul] },
    adicDetBaseChangeEquiv_one_tmul_injective hJ' e', ?_⟩
  intro F _ h h₀ hh G _ hinj hG x
  have hG₀ : G.N 0 = ⊤ := by simp [← hG 0 h.zero_le, h₀]
  have := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  have := hasFiniteProjectiveGradedPieces_baseChange hD hG₀
  have hG' : ∀ i ≤ h, (((F.baseChange A').N i).baseChange D).map e'.toLinearMap =
      (G.baseChange D).N i := fun i hi ↦ by
    rw [baseChange_N, baseChange_N, ← hG i hi]
    have h₁ := Submodule.map_baseChange_baseChange (LinearEquiv.refl A' (A' ⊗[A] M)).toLinearMap
      e'.toLinearMap (e'.toLinearMap ∘ₗ
        (AlgebraTensorModule.cancelBaseChange A A' D D M).symm.toLinearMap) (by simp) (F.N i)
    have h₂ := Submodule.map_baseChange_baseChange e.toLinearMap
      (LinearEquiv.refl D (D ⊗[B] M')).toLinearMap (e'.toLinearMap ∘ₗ
        (AlgebraTensorModule.cancelBaseChange A A' D D M).symm.toLinearMap) (by simp [e']) (F.N i)
    simpa using h₁.trans h₂.symm
  have key := detLineAdicEquiv_baseChange (F := F.baseChange A') (G := G.baseChange D) (h := h) hJ'
    e' hG' (by simp [h₀]) (by simp [hh])
    (detLineBaseChangeEquiv (G := F.baseChange A') (.refl A' _) (fun _ _ ↦ by simp)
      (fun i _ ↦ lTensor_subtype_N_injective' hI h₀ i) (1 ⊗ₜ x))
  rw [detLineBaseChangeAdicEquiv, detLineBaseChangeAdicEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply]
  refine Eq.trans (congrArg _ ?_) key
  let e'' := (AlgebraTensorModule.cancelBaseChange A A' D D M).symm ≪≫ₗ e'
  exact (detLineBaseChangeEquiv_trans (H := G.baseChange D) e (.refl D _) e'' (by simp [e'', e'])
    _ _ _ _ 1 x).trans (detLineBaseChangeEquiv_trans (H := G.baseChange D) (.refl A' _) e' e''
      (by simp [e'']) _ _ _ _ 1 x).symm

end Tower

end Filtration
end Ideal
