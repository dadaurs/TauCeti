/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op

/-!
# Limits in families of functors

Let `q : X ⟶ B` be a coCartesian fibration with fibrewise limits of the weakly contractible shape
`Jᵒᵖ`. We show that the family of functors `SSet.ihomFamily q f` has these limits for diagrams with
constant parameter, and that they are computed pointwise. This is dual to the case of colimits.

## Main results

* `SSet.isLimitCone_of_forall_evalAt`, `SSet.exists_isLimitCone_evalAt`: limits of functors are
  computed pointwise.
* `SSet.ihomFamily.exists_isLimitCone_evalAt`: limits in families of functors.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.1.2.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X B K Z J : SSet.{u}}

/-- Pointwise limit cones of functors are limit cones. -/
theorem isLimitCone_of_forall_evalAt [X.Quasicategory] {χ : (join J Δ[0]).op ⟶ (ihom K).obj X}
    (h : ∀ k, IsLimitCone (χ ≫ evalAt k X)) : IsLimitCone χ := by
  rw [isLimitCone_iff, ← isColimitCocone_comp_iff_of_isIso _ (ihomOpIso K X).hom]
  refine isColimitCocone_of_forall_evalAt _ fun k ↦ ?_
  obtain ⟨k, rfl⟩ := K.opObjEquiv.symm.surjective k
  rw [Category.assoc, ihomOpIso_hom_comp_evalAt, ← opTranspose_comp]
  exact isLimitCone_iff.1 (h k)

/-- **Limits of functors are computed pointwise.** -/
theorem exists_isLimitCone_evalAt [X.Quasicategory] (d : J.op ⟶ (ihom K).obj X)
    (h : ∀ k, ∃ χ : (join J Δ[0]).op ⟶ X,
      opFunctor.map (join.inl _ _) ≫ χ = d ≫ evalAt k X ∧ IsLimitCone χ) :
    ∃ χ : (join J Δ[0]).op ⟶ (ihom K).obj X, opFunctor.map (join.inl _ _) ≫ χ = d ∧
      IsLimitCone χ ∧ ∀ k, IsLimitCone (χ ≫ evalAt k X) := by
  have hpt (k : K.op _⦋0⦌) : ∃ φ : join J Δ[0] ⟶ X.op,
      join.inl _ _ ≫ φ = (opTranspose d ≫ (ihomOpIso K X).hom) ≫ evalAt k X.op ∧
        IsColimitCocone φ := by
    obtain ⟨k, rfl⟩ := K.opObjEquiv.symm.surjective k
    obtain ⟨χ, hχ, hχ'⟩ := h k
    refine ⟨opTranspose χ, ?_, isLimitCone_iff.1 hχ'⟩
    rw [← opTranspose_map_comp, hχ, Category.assoc, ihomOpIso_hom_comp_evalAt, opTranspose_comp]
  obtain ⟨θ, hθ, hθc⟩ := (exists_isColimitCocone_iff (opTranspose d ≫ (ihomOpIso K X).hom)).2
    (coslice.exists_isColimit_of_forall_evalAt fun k ↦ (exists_isColimitCocone_iff _).1 (hpt k))
  have hev := hθc.comp_evalAt fun k ↦ by rw [hθ]; exact hpt k
  let χ : (join J Δ[0]).op ⟶ (ihom K).obj X := opTranspose.symm (θ ≫ (ihomOpIso K X).inv)
  have hχ : opTranspose χ = θ ≫ (ihomOpIso K X).inv := Equiv.apply_symm_apply _ _
  refine ⟨χ, opTranspose.injective ?_, ?_, fun k ↦ ?_⟩
  · rw [opTranspose_map_comp, hχ, reassoc_of% hθ, Iso.hom_inv_id, Category.comp_id]
  · rw [isLimitCone_iff, hχ]
    exact (isColimitCocone_comp_iff_of_isIso _ _).2 hθc
  · rw [isLimitCone_iff, opTranspose_comp, hχ, ← ihomOpIso_hom_comp_evalAt, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact hev _

namespace ihomFamily

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B} [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
  [IsWeaklyContractible J]

/-- Constant cones of a weakly contractible shape are limit cones. -/
private lemma isLimitCone_const {Y : SSet.{u}} [Y.Quasicategory] (y : Y _⦋0⦌) :
    IsLimitCone (const y : (join J Δ[0]).op ⟶ Y) := by
  rw [isLimitCone_iff, opTranspose_const]
  exact isColimitCocone_const_of_isWeaklyContractible _

/-- **Limits in families of functors.** They exist, and are computed pointwise. -/
theorem exists_isLimitCone_evalAt (hq : HasFiberwiseLimits J q) {z : Z _⦋0⦌}
    (d : J.op ⟶ ihomFamily q f) (hd : d ≫ π q f = const z) :
    ∃ χ : (join J Δ[0]).op ⟶ ihomFamily q f, opFunctor.map (join.inl _ _) ≫ χ = d ∧
      IsLimitCone χ ∧ χ ≫ π q f = const z ∧ ∀ k, IsLimitCone (χ ≫ evalAt q f k) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hpt (k : K _⦋0⦌) : ∃ θ : (join J Δ[0]).op ⟶ X,
      opFunctor.map (join.inl _ _) ≫ θ = (d ≫ toIhom q f) ≫ SSet.evalAt k X ∧ IsLimitCone θ ∧
        IsLimitCone (θ ≫ q) := by
    obtain ⟨θ, h₁, h₂, h₃⟩ := hasFiberwiseLimits_iff.1 hq _ (d ≫ evalAt q f k) (evalAt_comp hd k)
    refine ⟨θ, by rw [h₁, Category.assoc, toIhom_evalAt], h₂, ?_⟩
    rw [h₃]
    exact isLimitCone_const _
  obtain ⟨θ, hθ, hθc, hev⟩ := SSet.exists_isLimitCone_evalAt (d ≫ toIhom q f) fun k ↦
    (hpt k).imp fun _ h ↦ ⟨h.1, h.2.1⟩
  have hθq : IsLimitCone (θ ≫ (ihom K).map q) :=
    isLimitCone_of_forall_evalAt fun k ↦ by
      obtain ⟨θ', h, hc, hp⟩ := hpt k
      rw [Category.assoc, ihom_map_evalAt, ← Category.assoc]
      exact hc.comp_of_comp (hev k) (by rw [h, reassoc_of% hθ, Category.assoc]) hp
  obtain ⟨ψ, h₁, h₂, h₃, h₄⟩ := exists_isColimitCocone_of_isPullback
    ((isPullback q f).map opFunctor) (d := opTranspose d) (t := Z.opObjEquiv.symm z)
    (by rw [← opTranspose_comp, hd, opTranspose_const]) (θ := opTranspose θ)
    (by rw [← opTranspose_map_comp, hθ, opTranspose_comp]) (isLimitCone_iff.1 hθc)
    (by rw [← opTranspose_comp]; exact isLimitCone_iff.1 hθq)
  obtain ⟨χ, rfl⟩ := opTranspose.surjective ψ
  have h₄' : IsLimitCone (χ ≫ toIhom q f) := by rwa [isLimitCone_iff, opTranspose_comp]
  have h₁' : opFunctor.map (join.inl _ _) ≫ χ = d :=
    opTranspose.injective (by rw [opTranspose_map_comp, h₁])
  refine ⟨χ, h₁', isLimitCone_iff.2 h₂,
    opTranspose.injective (by rw [opTranspose_comp, h₃, opTranspose_const]),
    fun k ↦ ?_⟩
  rw [← toIhom_evalAt, ← Category.assoc]
  exact hθc.comp_of_comp h₄' (by rw [hθ, reassoc_of% h₁']) (hev k)

end ihomFamily

end SSet
