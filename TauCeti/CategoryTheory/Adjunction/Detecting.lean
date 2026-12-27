/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Generator.Basic

/-!
# Transformations of left adjoint functors and detecting families

A natural transformation between left adjoint functors is an isomorphism as soon as it is one on a
detecting family of objects (`CategoryTheory.NatTrans.isIso_of_isDetecting_of_isLeftAdjoint`). For
functors between triangulated categories this gives a comparison result which does not require the
transformation to commute with shifts.

A component of the conjugate of a transformation of left adjoints is invertible if and only if the
transformation induces bijections on the corresponding morphisms
(`CategoryTheory.isIso_conjugateEquiv_app_iff`).

We also show that a left adjoint functor `T` between the ambient categories of two reflective
subcategories induces a left adjoint functor between the subcategories, provided that the right
adjoint of `T` maps the target subcategory to the source subcategory
(`CategoryTheory.Adjunction.isLeftAdjoint_comp_comp_of_essImage`).
-/

public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- Under the adjunctions `F ⊣ G` and `F' ⊣ G'`, composition with the conjugate of `α : F' ⟶ F`
corresponds to composition with `α`. -/
private lemma homEquiv_comp_conjugateEquiv_app {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G)
    (adj' : F' ⊣ G') (α : F' ⟶ F) (V : C) (Z : D) (g : F.obj V ⟶ Z) :
    adj.homEquiv V Z g ≫ (conjugateEquiv adj adj' α).app Z = adj'.homEquiv V Z (α.app V ≫ g) := by
  rw [← Equiv.symm_apply_eq]
  simp [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]

/-- Let `F ⊣ G` and `F' ⊣ G'` be adjunctions. The conjugate `G ⟶ G'` of a transformation
`α : F' ⟶ F` is invertible at `Z` if and only if composition with `α` is bijective on the morphisms
to `Z`. -/
lemma isIso_conjugateEquiv_app_iff {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : F' ⟶ F) (Z : D) :
    IsIso ((conjugateEquiv adj adj' α).app Z) ↔
      ∀ V, Function.Bijective fun g : F.obj V ⟶ Z ↦ α.app V ≫ g := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun V ↦ ?_
  rw [← Equiv.bijective_comp (adj.homEquiv V Z), ← Equiv.comp_bijective _ (adj'.homEquiv V Z)]
  exact iff_of_eq (congrArg _ (funext fun g ↦ homEquiv_comp_conjugateEquiv_app adj adj' α V Z g))

/-- **A transformation of left adjoints is an isomorphism if it is so on a detecting family.** -/
theorem NatTrans.isIso_of_isDetecting_of_isLeftAdjoint {F₁ F₂ : C ⥤ D} [F₁.IsLeftAdjoint]
    [F₂.IsLeftAdjoint] (τ : F₁ ⟶ F₂) {P : ObjectProperty C} (hP : P.IsDetecting)
    (h : ∀ X, P X → IsIso (τ.app X)) : IsIso τ := by
  let adj₁ := Adjunction.ofIsLeftAdjoint F₁
  let adj₂ := Adjunction.ofIsLeftAdjoint F₂
  have (Z : D) : IsIso ((conjugateEquiv adj₂ adj₁ τ).app Z) := by
    refine hP _ fun X hX ↦ Function.bijective_iff_existsUnique _ |>.1 ?_
    have := h X hX
    have hb : Function.Bijective fun k : F₂.obj X ⟶ Z ↦ τ.app X ≫ k :=
      (asIso (τ.app X)).homFromEquiv.symm.bijective
    rw [← Equiv.bijective_comp (adj₂.homEquiv X Z)]
    refine (iff_of_eq (congrArg _ (funext fun k ↦ ?_))).2
      ((adj₁.homEquiv X Z).bijective.comp hb)
    exact homEquiv_comp_conjugateEquiv_app adj₂ adj₁ τ X Z k
  have := NatIso.isIso_of_isIso_app (conjugateEquiv adj₂ adj₁ τ)
  exact conjugateEquiv_of_iso adj₂ adj₁ τ

/-- Let `ι : C' ⥤ C` and `ι' : D' ⥤ D` be fully faithful functors with left adjoints `G` and `G'`.
If `T ⊣ H` is an adjunction between `C` and `D`, and `H` maps the objects in the image of `ι'` to
the essential image of `ι`, then the functor `G' ∘ T ∘ ι` between the subcategories is a left
adjoint. -/
theorem Adjunction.isLeftAdjoint_comp_comp_of_essImage {C' D' : Type*} [Category* C']
    [Category* D'] {ι : C' ⥤ C} [ι.Full] [ι.Faithful] {G : C ⥤ C'} (a : G ⊣ ι) {ι' : D' ⥤ D}
    {G' : D ⥤ D'} (a' : G' ⊣ ι') {T : C ⥤ D} {H : D ⥤ C} (adj : T ⊣ H)
    (h : ∀ Z, ι.essImage (H.obj (ι'.obj Z))) : (ι ⋙ T ⋙ G').IsLeftAdjoint := by
  have (Z : D') : IsIso (a.unit.app (H.obj (ι'.obj Z))) := a.isIso_unit_app_iff_mem_essImage.2 (h Z)
  exact ((adj.comp a').restrictFullyFaithful (L := ι ⋙ T ⋙ G') (R := (ι' ⋙ H) ⋙ G)
    (.ofFullyFaithful ι) (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm
    (NatIso.ofComponents (fun Z ↦ asIso (a.unit.app (H.obj (ι'.obj Z))))
      fun f ↦ a.unit.naturality (H.map (ι'.map f)))).isLeftAdjoint

end CategoryTheory
