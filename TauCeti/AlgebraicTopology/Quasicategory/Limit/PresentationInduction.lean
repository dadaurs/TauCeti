/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Join
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit

/-!
# Induction for quasicategories presented by generators and relations

Let `k : A ⟶ B` present a quasicategory `B` with colimits of certain shapes. Every object of `B` is
obtained from the generators by the colimits: a property of the objects of `B` which is invariant
under equivalences, closed under the colimits and satisfied by the generators is satisfied by every
object.

## Main results

* `SSet.IsColimitPresentation.induction`.
-/

public section

open CategoryTheory Limits Simplicial

universe u w'

namespace SSet

variable {ι : Type w'} {K : ι → SSet.{u}} {X : SSet.{u}}

/-- The inclusion of a full subcategory which is closed under equivalences is a categorical
fibration. -/
lemma categoricalFibration_fullEnhancedSubcategory_ι {P : X _⦋0⦌ → Prop}
    (hP : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsEquivalence → P x → P y) :
    CategoricalFibration (X.fullEnhancedSubcategory P).ι where
  exists_isEquivalence_lift x y e he := by
    have hx : P x.val := (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 x.property
    have hy : P y := hP e he hx
    have hPe : e.edge ∈ (X.fullEnhancedSubcategory P).obj _ :=
      (Edge.mem_fullEnhancedSubcategory_obj_iff P e).2 ⟨hx, hy⟩
    let e' : Edge (X := (X.fullEnhancedSubcategory P : SSet)) x
        ⟨y, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hy⟩ :=
      .mk ⟨e.edge, hPe⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    exact ⟨_, e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e').1 he, rfl⟩

/-- The inclusion of a full subcategory reflects colimit cocones. -/
lemma isColimitCocone_of_comp_fullEnhancedSubcategory_ι {L X : SSet.{u}} (P : X _⦋0⦌ → Prop)
    (φ : join L Δ[0] ⟶ X.fullEnhancedSubcategory P)
    (hφ : IsColimitCocone (φ ≫ (X.fullEnhancedSubcategory P).ι)) : IsColimitCocone φ := by
  rw [isColimitCocone_iff_of_eq rfl]
  refine coslice.isColimit_of_map_fullEnhancedSubcategory_ι P _ _ ?_
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]

section Shapes

variable [X.Quasicategory] {P : X _⦋0⦌ → Prop}
  (hP : ∀ (i : ι) (φ : join (K i) Δ[0] ⟶ X), IsColimitCocone φ →
    (∀ a : K i _⦋0⦌, P ((join.inl _ _ ≫ φ).app _ a)) → P (yonedaEquiv (join.inr _ _ ≫ φ)))

include hP

omit [X.Quasicategory] in
private lemma range_le_fullEnhancedSubcategory {i : ι} {φ : join (K i) Δ[0] ⟶ X}
    (hφ : IsColimitCocone φ) (h : ∀ a : K i _⦋0⦌, P ((join.inl _ _ ≫ φ).app _ a)) :
    Subcomplex.range φ ≤ X.fullEnhancedSubcategory P := by
  refine (join.range_le_fullEnhancedSubcategory_iff P φ).2
    ⟨(range_le_fullEnhancedSubcategory_iff P _).2 h,
      (range_le_fullEnhancedSubcategory_iff P _).2 fun z ↦ ?_⟩
  obtain rfl : z = yonedaEquiv (𝟙 _) :=
      yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact hP i φ hφ h

private lemma isColimitCocone_comp_fullEnhancedSubcategory_ι_iff
    (hX : HasColimitsOfShapes K X) {i : ι}
    (φ : join (K i) Δ[0] ⟶ X.fullEnhancedSubcategory P) :
    IsColimitCocone (φ ≫ (X.fullEnhancedSubcategory P).ι) ↔ IsColimitCocone φ := by
  let p := join.inl _ _ ≫ φ
  let c : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨ψ, hψ, hψ'⟩ := hX i (p ≫ (X.fullEnhancedSubcategory P).ι)
  rw [isColimitCocone_iff_of_eq (f := p) rfl, ← coslice.isColimit_map_fullEnhancedSubcategory_ι_iff
    P p (coslice.objEquiv.symm ⟨ψ, hψ⟩) ((isColimitCocone_iff_of_eq hψ).1 hψ') ?_,
    ← isColimitCocone_comp_iff, hc]
  rw [coslice.π_app, Equiv.apply_symm_apply]
  refine hP i ψ hψ' fun a ↦ ?_
  rw [hψ]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (p.app _ a).property

/-- A full subcategory closed under colimits of given shapes has these colimits. -/
lemma hasColimitsOfShapes_fullEnhancedSubcategory (hX : HasColimitsOfShapes K X) :
    HasColimitsOfShapes K (X.fullEnhancedSubcategory P : SSet) := fun i f ↦ by
  obtain ⟨φ, hφ, hφ'⟩ := hX i (f ≫ (X.fullEnhancedSubcategory P).ι)
  have h := range_le_fullEnhancedSubcategory hP hφ' fun a ↦ by
    rw [hφ]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (f.app _ a).property
  refine ⟨Subcomplex.lift φ h, ?_, ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hφ]
  · rwa [← isColimitCocone_comp_fullEnhancedSubcategory_ι_iff hP hX, Subcomplex.lift_ι]

/-- The inclusion of a full subcategory closed under colimits of given shapes preserves them. -/
lemma preservesColimitsOfShapes_fullEnhancedSubcategory_ι (hX : HasColimitsOfShapes K X) :
    PreservesColimitsOfShapes K (X.fullEnhancedSubcategory P).ι := fun _ φ hφ ↦
  (isColimitCocone_comp_fullEnhancedSubcategory_ι_iff hP hX φ).2 hφ

end Shapes

/-- **Induction for presented quasicategories.** Let `k : A ⟶ B` present a quasicategory with
colimits of the shapes `K i`, and let `P` be a property of the objects of `B` which is invariant
under equivalences, closed under the colimits of these shapes, and satisfied by the images of the
vertices of `A`. Then every object of `B` has the property `P`. -/
theorem IsColimitPresentation.induction {A B : SSet.{u}}
    {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} {k : A ⟶ B} (h : IsColimitPresentation K R k)
    {P : B _⦋0⦌ → Prop} (hP : ∀ ⦃x y : B _⦋0⦌⦄ (e : Edge x y), e.IsEquivalence → P x → P y)
    (hP' : ∀ (i : ι) (φ : join (K i) Δ[0] ⟶ B), IsColimitCocone φ →
      (∀ a : K i _⦋0⦌, P ((join.inl _ _ ≫ φ).app _ a)) → P (yonedaEquiv (join.inr _ _ ≫ φ)))
    (hk : ∀ a : A _⦋0⦌, P (k.app _ a)) (b : B _⦋0⦌) : P b := by
  have := h.quasicategory
  have := categoricalFibration_fullEnhancedSubcategory_ι hP
  have hB := h.hasColimitsOfShapes
  obtain ⟨l, -, hl, -⟩ := h.exists_lift (B.fullEnhancedSubcategory P).ι
    (hasColimitsOfShapes_fullEnhancedSubcategory hP' hB)
    (preservesColimitsOfShapes_fullEnhancedSubcategory_ι hP' hB)
    (Subcomplex.lift k ((range_le_fullEnhancedSubcategory_iff P k).2 hk)) (𝟙 B)
    (by rw [Subcomplex.lift_ι, Category.comp_id])
    (fun i φ hφ ↦ by
      rw [← isColimitCocone_comp_fullEnhancedSubcategory_ι_iff hP' hB, Category.assoc,
        Subcomplex.lift_ι]
      exact h.isColimitCocone φ hφ)
    (fun i φ hφ ↦ by rwa [Category.comp_id])
  have hb : (l.app _ b).val = b := congrArg (fun f : B ⟶ B ↦ f.app _ b) hl
  exact hb ▸ (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (l.app _ b).property

end SSet
