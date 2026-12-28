/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanDeformation
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# The mapping anima for the minimal geometric setup

The inclusion of arrows into spans with right leg an equivalence is a
simplicial homotopy equivalence. We lift the deformation of the universal
span to the diagram anima. Its final map factors through the inclusion.
On the subspace of arrows the entire homotopy factors through it.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.spanAnima

variable {C : SSet.{u}} [Quasicategory C] (x y : C _⦋0⦌)

/-- A homotopy inverse to the inclusion of families with the identity right leg. -/
theorem exists_inclusion_inverse :
    ∃ r : spanAnima (C.core.obj (op ⦋1⦌)) x y ⟶ C.mappingSpace y x,
      Nonempty (Homotopy (𝟙 _) (inclusion x y ≫ r)) ∧
      Nonempty (Homotopy (𝟙 _) (r ≫ inclusion x y)) := by
  let Z := spanAnima (C.core.obj (op ⦋1⦌)) x y
  let M := (C.mappingSpace y x : SSet)
  let s := diagramAnima.homEquiv _ _ _ (𝟙 Z)
  obtain ⟨t, ht, h₀, hr⟩ := exists_deformation s.property
  let H := (diagramAnima.homEquiv _ _ _).symm ⟨t, ht⟩
  have hH : (diagramAnima.homEquiv _ _ _ H).val = t :=
    congrArg Subtype.val ((diagramAnima.homEquiv _ _ _).apply_symm_apply _)
  have e₀ : ι₀ ≫ H = 𝟙 Z := by
    apply (diagramAnima.homEquiv _ _ _).injective
    apply Subtype.ext
    rw [diagramAnima.homEquiv_comp, hH]
    exact h₀
  have e₁ : right ▷ Z ≫ (diagramAnima.homEquiv _ _ _ (ι₁ ≫ H)).val = const y := by
    rw [diagramAnima.homEquiv_comp, hH, ← whisker_exchange_assoc, hr, shrink_end,
      (endpoints_iff.mp s.property.fixed).2, comp_const]
  obtain ⟨r, er⟩ := (exists_inclusion_iff _).2 e₁
  have hM : right ▷ _ ≫
      (diagramAnima.homEquiv _ _ _ (inclusion x y ▷ Δ[1] ≫ H)).val = const y := by
    rw [diagramAnima.homEquiv_comp, hH, ← whisker_exchange_assoc, hr, shrink_precomp,
      whisker_exchange_assoc]
    change shrink (right ▷ M ≫ shape.obj ⦋1⦌ ◁ inclusion x y ≫
      (diagramAnima.homEquiv _ _ _ (𝟙 Z)).val) = _
    rw [← diagramAnima.homEquiv_comp, Category.comp_id]
    have h := inclusion_right x y (𝟙 M)
    rw [Category.id_comp] at h
    rw [h, shrink_const]
  obtain ⟨G, hG⟩ := (exists_inclusion_iff _).2 hM
  refine ⟨r, ⟨.mk' G ?_ ?_⟩, ⟨.mk' H e₀ er.symm⟩⟩
  · rw [← cancel_mono (inclusion x y), Category.assoc, hG, ι₀_comp_assoc, e₀,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (inclusion x y), Category.assoc, hG, ι₁_comp_assoc, Category.assoc, er]

/-- Spans with invertible right leg have the homotopy type of the mapping space
in the reverse direction. -/
theorem isWeakHomotopyEquivalence_inclusion :
    IsWeakHomotopyEquivalence (inclusion x y) := by
  obtain ⟨r, ⟨G⟩, ⟨H⟩⟩ := exists_inclusion_inverse x y
  exact (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).2
    ⟨r, G.nonempty_symm, H.nonempty_symm⟩

end SSet.corr.spanAnima
