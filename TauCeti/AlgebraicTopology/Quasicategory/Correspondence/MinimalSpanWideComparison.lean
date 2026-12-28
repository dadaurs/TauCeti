/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanWide
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanWideReverse
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanEquivalence

/-!
# The covariant class of spans

Consider spans with invertible left leg and admissible right leg. Both
legs are admissible, so the entire family can be computed in the wide
subcategory. Reversal and the comparison for the minimal setup identify
this anima with the mapping space of the wide subcategory.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.spanAnima

variable {C D K : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The space of spans in the covariant class, with fixed source and target. -/
noncomputable abbrev covariantAnima (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌) : SSet.{u} :=
  diagramAnima (boundary.descOne (tip 0) (tip 1)) (boundary.descOne x y)
    (fun f ↦ yonedaEquiv (left ≫ f) ∈ C.core.obj (op ⦋1⦌) ∧ yonedaEquiv (right ≫ f) ∈ E)

lemma descOne_postcomp (g : D ⟶ C) (x y : D _⦋0⦌) :
    boundary.descOne x y ≫ g = boundary.descOne (g.app _ x) (g.app _ y) := by
  apply boundary.hom_ext
  intro i
  rw [boundary.ι_descOne_assoc, boundary.ι_descOne]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> exact const_comp _ _

/-- A span diagram takes values in the wide subcategory precisely when both legs do. -/
lemma range_wide_iff (hE : IsGeometricSetup C E) (f : shape.obj ⦋1⦌ ⟶ C) :
    Subcomplex.range f ≤ wideSubcategory C E ↔
      yonedaEquiv (left ≫ f) ∈ E ∧ yonedaEquiv (right ≫ f) ∈ E := by
  have h (l : Δ[1] ⟶ shape.obj ⦋1⦌) :
      yonedaEquiv (l ≫ f) ∈ E ↔ Subcomplex.range (l ≫ f) ≤ wideSubcategory C E := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, hE.mem_wideSubcategory_one_iff]
  rw [h, h]
  refine ⟨fun hf ↦ ⟨(Subfunctor.range_comp_le _ _).trans hf,
    (Subfunctor.range_comp_le _ _).trans hf⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  rw [range_le_wideSubcategory_iff] at hl hr ⊢
  intro z
  rcases joint_surjective z with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact hl v
  · exact hr v

variable [Quasicategory C] (hE : IsGeometricSetup C E)
  (x y : (wideSubcategory C E : SSet) _⦋0⦌)

include hE in
lemma covariant_predicate_iff (f : shape.obj ⦋1⦌ ⟶ (wideSubcategory C E : SSet)) :
    yonedaEquiv (left ≫ f) ∈ (wideSubcategory C E : SSet).core.obj (op ⦋1⦌) ↔
    yonedaEquiv (left ≫ f ≫ (wideSubcategory C E).ι) ∈ C.core.obj (op ⦋1⦌) ∧
    yonedaEquiv (right ≫ f ≫ (wideSubcategory C E).ι) ∈ E := by
  rw [← Category.assoc, ← Category.assoc right, yonedaEquiv_comp, yonedaEquiv_comp,
    hE.mem_core_wide_iff]
  exact ⟨fun h ↦ ⟨h, (hE.mem_wideSubcategory_one_iff _).mp
    (yonedaEquiv (right ≫ f)).property⟩, And.left⟩

/-- Compute the covariant class entirely in the admissible wide subcategory. -/
noncomputable def covariantWideIso (hE : IsGeometricSetup C E) :
    leftAnima ((wideSubcategory C E : SSet).core.obj (op ⦋1⦌)) x y ≅
      covariantAnima E x.val y.val :=
  diagramAnima.wideIso hE (descOne_postcomp (wideSubcategory C E).ι x y)
    (fun f _ hf ↦ (range_wide_iff hE f).mpr ⟨hE.core_obj_subset hf.1, hf.2⟩)
    (covariant_predicate_iff hE)

include hE in
lemma homEquiv_covariantWideIso_hom [Quasicategory (wideSubcategory C E : SSet)]
    (f : K ⟶ leftAnima ((wideSubcategory C E : SSet).core.obj (op ⦋1⦌)) x y) :
    (diagramAnima.homEquiv _ _ _ (f ≫ (covariantWideIso x y hE).hom)).val =
      (diagramAnima.homEquiv _ _ _ f).val ≫ (wideSubcategory C E).ι := by
  unfold covariantWideIso
  erw [diagramAnima.homEquiv_wideIso_hom]

/-- Include an admissible arrow by giving it the identity left leg. -/
noncomputable def covariantInclusion (hE : IsGeometricSetup C E) :
    ((wideSubcategory C E : SSet).mappingSpace x y : SSet) ⟶ covariantAnima E x.val y.val := by
  have := hE.quasicategory_wideSubcategory
  exact inclusion y x ≫ (reverseIso _ x y).hom ≫ (covariantWideIso x y hE).hom

include hE in
lemma homEquiv_covariantInclusion
    (f : K ⟶ (wideSubcategory C E : SSet).mappingSpace x y) :
    (diagramAnima.homEquiv _ _ _ (f ≫ covariantInclusion x y hE)).val =
      lower ⦋1⦌ ▷ K ≫ (mappingSpace.familyEquiv x y f).val ≫ (wideSubcategory C E).ι := by
  have := hE.quasicategory_wideSubcategory
  unfold covariantInclusion
  rw [← Category.assoc, ← Category.assoc, homEquiv_covariantWideIso_hom,
    homEquiv_reverseIso_hom, homEquiv_comp_inclusion, ← comp_whiskerRight_assoc,
    reverse_upper, Category.assoc]

include hE in
/-- Admissible arrows model the entire anima of spans with invertible left leg. -/
theorem isWeakHomotopyEquivalence_covariantInclusion :
    IsWeakHomotopyEquivalence (covariantInclusion x y hE) := by
  have := hE.quasicategory_wideSubcategory
  have := isWeakHomotopyEquivalence_inclusion y x
  unfold covariantInclusion
  infer_instance

end SSet.corr.spanAnima
