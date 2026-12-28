/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Cocone
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
import Mathlib.CategoryTheory.LiftingProperties.Limits
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Precomposition
import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve

/-!
# The comparison map of a left Kan extension

Let `A` be the full subcategory of a quasicategory `B` on a predicate `P`, and `F : B ⟶ D` a functor
to a quasicategory whose restriction to `A` has a left Kan extension. Then there are a left Kan
extension `Ψ` of this restriction and a natural transformation `θ : Ψ ⟶ F` that is constant on `A`
(`SSet.exists_comparison_leftKanExtension`).

To construct both at the same time, extend the restriction of `F ∘ fst : B × Δ[1] ⟶ D` to the full
subcategory of `B × Δ[1]` on the vertices that lie in `A` or over the final vertex of `Δ[1]`. A
vertex over the initial vertex receives no maps from vertices over the final one, so on the initial
end the extension is a left Kan extension from `A`.

## Main results

* `SSet.leftComma.isColimit_pointwiseCocone_fullEnhancedSubcategory_ι`: the pointwise cocones at the
  vertices of the full subcategory are colimit cocones.
* `SSet.exists_comparison_leftKanExtension`: the comparison map.
* `SSet.exists_arrow_leftKanExtension`: the comparison map as a map to the quasicategory of arrows.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.3.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial

namespace SSet

variable {B D : SSet.{u}} [Quasicategory B] [Quasicategory D]

/-- At a vertex of a full subcategory of a quasicategory, the pointwise cocone of every map to a
quasicategory is a colimit cocone. -/
theorem leftComma.isColimit_pointwiseCocone_fullEnhancedSubcategory_ι {P : B _⦋0⦌ → Prop}
    (G : B ⟶ D) {b : B _⦋0⦌} (hb : P b) :
    coslice.IsColimit _ (pointwiseCocone (B.fullEnhancedSubcategory P).ι b G) := by
  rw [isColimit_pointwiseCocone_iff_isLimit_op]
  let i := (B.fullEnhancedSubcategory P).ι
  let a : (B.fullEnhancedSubcategory P : SSet) _⦋0⦌ :=
    ⟨b, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hb⟩
  exact comma.isLimit_pointwiseCone_app (opFunctor.map i) (opObjEquiv.symm a) (fun n ↦ by
    have := (hasLiftingProperty_boundary_ι_opFunctor_map_iff i (n + 1)).2
      (hasLiftingProperty_fullEnhancedSubcategory_ι P _ fun y ↦
        ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩)
    exact (comma.isPullback _ _).hasLiftingProperty _) (opFunctor.map G)

/-- The inclusion of the initial end of a cylinder is a right fibration. -/
instance rightFibration_ι₀ (X : SSet.{u}) : RightFibration (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  have hU : Subcomplex.range (ι₀ : X ⟶ X ⊗ Δ[1]) =
      (stdSimplex.initialFace 0).preimage (snd X Δ[1]) := by
    ext ⟨⟨d⟩⟩ x
    change _ ↔ (snd X Δ[1]).app _ x ∈ (stdSimplex.initialFace 0).obj _
    rw [stdSimplex.mem_initialFace_iff]
    refine ⟨?_, fun h ↦ ⟨x.1, Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_)⟩⟩
    · rintro ⟨y, rfl⟩
      exact le_rfl
    · exact (le_antisymm ((stdSimplex.monotone_apply _ (Fin.le_last j)).trans h)
        (Fin.zero_le _)).symm
  have h : RightFibration (Subcomplex.range (ι₀ : X ⟶ X ⊗ Δ[1])).ι := by
    rw [hU]
    exact .of_isPullback (Subcomplex.isPullback_fromPreimage _ _)
  have : Mono (ι₀ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst X)
  have h' : IsIso (Subcomplex.toRange (ι₀ : X ⟶ X ⊗ Δ[1])) := inferInstance
  exact ⟨(rightFibrations.arrow_mk_iso_iff (Arrow.isoMk (asIso (Subcomplex.toRange
    (ι₀ : X ⟶ X ⊗ Δ[1]))) (Iso.refl _) (by simp))).2 h.mem⟩

/-- **The comparison map of a left Kan extension.** Let `F : B ⟶ D` be a map of quasicategories
whose restriction to the full subcategory `A` of `B` on `P` has colimits over the comma simplicial
sets of the vertices outside `A`. Then there is a natural transformation to `F`, constant on `A`,
from a left Kan extension of the restriction of `F` to `A`. -/
theorem exists_comparison_leftKanExtension (P : B _⦋0⦌ → Prop) (F : B ⟶ D)
    (hF : ∀ b, ¬ P b → ∃ c, coslice.IsColimit (leftComma.π (B.fullEnhancedSubcategory P).ι b ≫
      (B.fullEnhancedSubcategory P).ι ≫ F) c) :
    ∃ θ : B ⊗ Δ[1] ⟶ D, (B.fullEnhancedSubcategory P).ι ▷ Δ[1] ≫ θ =
        fst _ _ ≫ (B.fullEnhancedSubcategory P).ι ≫ F ∧ ι₁ ≫ θ = F ∧
      ∀ b, coslice.IsColimit _
        (leftComma.pointwiseCocone (B.fullEnhancedSubcategory P).ι b (ι₀ ≫ θ)) := by
  let v (x : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : Prop :=
    P ((fst B Δ[1]).app _ x) ∨ (snd B Δ[1]).app _ x = stdSimplex.obj₀Equiv.symm 1
  let A' := (B ⊗ Δ[1] : SSet.{u}).fullEnhancedSubcategory v
  have hA : A'.preimage ι₀ = B.fullEnhancedSubcategory P := by
    rw [preimage_fullEnhancedSubcategory]
    congr 1
    funext b
    refine propext (or_iff_left fun h ↦ ?_)
    exact zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h)
  obtain ⟨s, sq⟩ : ∃ s : (B.fullEnhancedSubcategory P : SSet) ⟶ A',
      IsPullback s (B.fullEnhancedSubcategory P).ι A'.ι ι₀ := by
    rw [← hA]
    exact ⟨_, Subcomplex.isPullback_fromPreimage _ _⟩
  let G : (A' : SSet) ⟶ D := A'.ι ≫ fst _ _ ≫ F
  have hG (x) : ∃ c, coslice.IsColimit (leftComma.π A'.ι x ≫ G) c := by
    by_cases hx : v x
    · exact ⟨_, leftComma.isColimit_pointwiseCocone_fullEnhancedSubcategory_ι (fst _ _ ≫ F) hx⟩
    · obtain ⟨b, rfl⟩ : ∃ b, x = (ι₀ : B ⟶ _).app _ b := by
        obtain ⟨b, t⟩ := x
        refine ⟨b, Prod.ext rfl ?_⟩
        obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        fin_cases t
        · rfl
        · exact (hx (.inr rfl)).elim
      have hb : ¬ P b := fun h ↦ hx (.inl h)
      have hf : IsFinal (leftComma.baseChange sq b) := by
        rw [← Category.comp_id (leftComma.baseChange sq b),
          isFinal_precomp_iff_of_rlp_monomorphisms (leftComma.rlp_baseChange sq b)]
        exact rightAnodyneExtensions.isFinal (rightAnodyneExtensions.id_mem _)
      refine (coslice.exists_isColimit_iff_of_isFinal hf ?_).1 (hF b hb)
      rw [Category.comp_id, leftComma.baseChange_π_assoc, reassoc_of% sq.w, ι₀_fst_assoc]
  obtain ⟨⟨θ, hθ⟩, h⟩ := app_surjective_of_rlp_monomorphisms
    (leftKanExtensions.rlp_restriction D v) _ ⟨_, mem_leftKanExtendable_iff.2 hG⟩
  obtain ⟨θ, rfl⟩ := (ihomObj₀Equiv _ D).symm.surjective θ
  have hθ' : A'.ι ≫ θ = G := by
    refine (ihomObj₀Equiv _ D).symm.injective ?_
    refine (pre_app_app_ihomObj₀Equiv_symm _ θ).symm.trans (Eq.trans ?_ (congrArg Subtype.val h))
    exact congr(($(leftKanExtensions.restriction_ι D _)).app _ ⟨_, hθ⟩).symm
  have key {Y : SSet.{u}} (f : Y ⟶ B ⊗ Δ[1]) (hf : ∀ y, v (f.app _ y)) :
      f ≫ θ = f ≫ fst _ _ ≫ F := by
    have hf' := (range_le_fullEnhancedSubcategory_iff _ f).2 hf
    rw [← Subcomplex.lift_ι f hf', Category.assoc, Category.assoc, hθ']
  refine ⟨θ, ?_, ?_, fun b ↦ ?_⟩
  · rw [key ((B.fullEnhancedSubcategory P).ι ▷ Δ[1]) fun ⟨a, _⟩ ↦
      .inl ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 a.property),
      whiskerRight_fst_assoc]
  · rw [key _ fun y ↦ .inr rfl, ι₁_fst_assoc]
  · exact leftComma.isColimit_pointwiseCocone_baseChange sq b
      (mem_leftKanExtensions_iff.1 hθ _)

/-- The comparison map from a left Kan extension of the restriction of `F` to the full subcategory
on `P`, as a map from `B` to the quasicategory of arrows of `D`: its target is `F`, its source is
the left Kan extension, and it is an equivalence at the vertices that satisfy `P`. -/
theorem exists_arrow_leftKanExtension (P : B _⦋0⦌ → Prop) (F : B ⟶ D)
    (hF : ∀ b, ¬ P b → ∃ c, coslice.IsColimit (leftComma.π (B.fullEnhancedSubcategory P).ι b ≫
      (B.fullEnhancedSubcategory P).ι ≫ F) c) :
    ∃ Θ : B ⟶ (ihom Δ[1]).obj D, Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D = F ∧
      (∀ b, P b → Θ.app _ b ∈ (isom D).obj (op ⦋0⦌)) ∧
      ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone (B.fullEnhancedSubcategory P).ι b
        (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) D)) := by
  obtain ⟨θ, h₁, h₂, h₃⟩ := exists_comparison_leftKanExtension P F hF
  have h (i : Fin 2) : curry (lift (snd _ _) (fst _ _) ≫ θ) ≫ evalAt (stdSimplex.obj₀Equiv.symm i) D
      = lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm i)) ≫ θ := by
    rw [curry_evalAt, comp_lift_assoc, lift_snd, lift_fst]
  refine ⟨curry (lift (snd _ _) (fst _ _) ≫ θ), (h 1).trans h₂, fun b hb ↦ ?_, fun b ↦ ?_⟩
  · refine isom.range_constMaps_le _ ⟨F.app _ b, ?_⟩
    have hc : (B.fullEnhancedSubcategory P).ι ≫ curry (lift (snd _ _) (fst _ _) ≫ θ) =
        (B.fullEnhancedSubcategory P).ι ≫ F ≫ constMaps Δ[1] D := by
      rw [constMaps_eq_curry (stdSimplex.obj₀Equiv.symm 0),
        ← curry_natural_left, ← curry_natural_left, ← curry_natural_left]
      have h' := congrArg (lift (snd Δ[1] _) (fst _ _) ≫ ·) h₁
      simp only [lift_whiskerRight_assoc, lift_fst_assoc] at h'
      rw [whiskerLeft_snd, whiskerLeft_snd_assoc, ← h',
        comp_lift_assoc, whiskerLeft_snd, whiskerLeft_fst]
    exact congr(($hc).app _ ⟨b, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hb⟩).symm
  · rw [h 0]
    exact h₃ b

end SSet
