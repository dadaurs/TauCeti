module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.Filtration.AssociatedGraded
import TauCeti.Algebra.Module.Projective.Vanishing
import TauCeti.RingTheory.Filtration.BaseChange

public section

open Function TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.Filtration M)

/-- If `x ∈ N j` and `1 ⊗ x` lies in the `B`-span of `N (j + 1)`, the class of `x` in the `j`-th
graded piece vanishes after base change to `B`. -/
private theorem one_tmul_mk_eq_zero {B : Type*} [CommRing B] [Algebra A B]
    (hI : Injective (I.subtype.lTensor B)) (h₀ : F.N 0 = ⊤) {j : ℕ}
    (hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)) {x : M}
    (hx : x ∈ F.N j) (hxB : (1 : B) ⊗ₜ[A] x ∈ (F.N (j + 1)).baseChange B) :
    (1 : B) ⊗ₜ[A] (Submodule.Quotient.mk ⟨x, hx⟩ : F.GradedPiece j) = 0 := by
  obtain ⟨z, hz⟩ := hxB
  have hz' : (Submodule.inclusion (F.mono j)).lTensor B z = 1 ⊗ₜ ⟨x, hx⟩ := by
    refine F.lTensor_subtype_N_injective hI h₀ j hgr ?_
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.subtype_comp_inclusion,
      LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hz, LinearMap.baseChange_eq_lTensor]
  have hcomp : Submodule.mkQ (Submodule.comap (F.N j).subtype (F.N (j + 1))) ∘ₗ
      Submodule.inclusion (F.mono j) = 0 :=
    LinearMap.ext fun y ↦ (F.gradedPiece_mk_eq_zero_iff _).2 y.property
  rw [← Submodule.mkQ_apply, ← LinearMap.lTensor_tmul, ← hz', ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]

theorem mem_N_iff_forall_one_tmul_mem_baseChange {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] (hI : ∀ i, Injective (I.subtype.lTensor (B i)))
    (hB : ∀ a : A, (∀ i, algebraMap A (B i) a ∈ I.map (algebraMap A (B i))) → a ∈ I)
    (h₀ : F.N 0 = ⊤) (j : ℕ)
    (hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)) (x : M) :
    x ∈ F.N j ↔ ∀ i, (1 : B i) ⊗ₜ[A] x ∈ (F.N j).baseChange (B i) := by
  refine ⟨fun hx i ↦ Submodule.tmul_mem_baseChange_of_mem 1 hx, fun h ↦ ?_⟩
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    have hgr' (k) (hk : k < j) := hgr k (hk.trans j.lt_succ_self)
    have hx : x ∈ F.N j := ih hgr' fun i ↦ Submodule.baseChange_mono (B i) (F.mono j) (h i)
    have := hgr j j.lt_succ_self
    -- `I` kills the graded piece, so it is enough that `1 ⊗ [x]` vanishes over `A ⧸ I`, which can
    -- be tested over the `B i ⧸ I B i`.
    rw [← F.gradedPiece_mk_eq_zero_iff ⟨x, hx⟩, ← (TensorProduct.quotTensorEquivQuotSMul _ I ≪≫ₗ
      Submodule.quotEquivOfEqBot _ (F.smul_top_gr_eq_bot j)).symm.map_eq_zero_iff]
    refine Module.Projective.eq_zero_of_forall_one_tmul_eq_zero
      (L := fun i ↦ B i ⧸ I.map (algebraMap A (B i))) (A := A ⧸ I) (fun a ha ↦ ?_) fun i ↦ ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hB a fun i ↦ Ideal.Quotient.eq_zero_iff_mem.1 (ha i))
    · have h0 := congrArg ((Ideal.Quotient.mkₐ A (I.map (algebraMap A (B i)))).toLinearMap.rTensor _)
        (F.one_tmul_mk_eq_zero (hI i) h₀ hgr' hx (h i))
      rw [map_zero, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h0
      rw [← (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ I) (B i ⧸ I.map (algebraMap A (B i)))
        (F.GradedPiece j)).map_eq_zero_iff, ← h0]
      simp [← quotTensorEquivQuotSMul_symm_mk]

end Ideal.Filtration
