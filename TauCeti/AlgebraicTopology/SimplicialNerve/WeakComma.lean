/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialCategory.PathSpace
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration

/-!
# Weak corepresentability and universal arrows

A morphism `φ : M ⟶ N` between copresheaves of Kan complexes on a simplicial category which is a
pointwise weak homotopy equivalence induces a map between the simplicial sets of elements which
preserves and detects initial vertices. Indeed `φ` factors through its mapping path space as a
section of a pointwise trivial fibration followed by a pointwise trivial fibration.

It follows that a morphism `m : X ⟶ Φ S` is a universal arrow from `X` to the functor `N(Φ)` of
simplicial nerves as soon as the maps `Hom(S, Y) ⟶ Hom(X, Φ Y)` are weak homotopy equivalences of
Kan complexes. This is the criterion for adjoints of simplicial functors in terms of mapping spaces,
without fibrancy conditions on the comparison maps.

## Main results

* `CategoryTheory.SimplicialCopresheaf.Hom.isInitialVertex_elementsMap_app_iff`.
* `CategoryTheory.SimplicialNerve.exists_isInitialVertex_comma_of_isWeakHomotopyEquivalence`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.4.2 and Corollary 5.2.4.5.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Simplicial Opposite SimplicialNerve
  MorphismProperty SSet

universe v u

namespace CategoryTheory

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

namespace SimplicialCopresheaf.Hom

variable {M N P : SimplicialCopresheaf C}

private lemma collageMap_comp {φ : Hom M N} {ψ : Hom N P} {ω : Hom M P}
    (h : ∀ X, φ.app X ≫ ψ.app X = ω.app X) :
    φ.collageMap.comp SSet ψ.collageMap = ω.collageMap := by
  have : (fun x y ↦ φ.mapHom x y ≫ ψ.mapHom x y) = ω.mapHom := by
    funext x y
    rcases x with _ | X <;> rcases y with _ | Y
    · rfl
    · exact h Y
    · rfl
    · rfl
  exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦
    (Category.comp_id _).trans (congrFun (congrFun this x) y)

/-- The maps between simplicial sets of elements are functorial. -/
lemma elementsMap_comp_of_app {φ : Hom M N} {ψ : Hom N P} {ω : Hom M P}
    (h : ∀ X, φ.app X ≫ ψ.app X = ω.app X) :
    φ.elementsMap ≫ ψ.elementsMap = ω.elementsMap := by
  refine P.isPullback_elements.hom_ext (coslice.hom_ext ?_) (by simp)
  rw [Category.assoc, elementsMap_ι, elementsMap_ι, elementsMap_ι_assoc,
    homEquiv_comp_cosliceMap, ← Category.assoc, homEquiv_comp_cosliceMap,
    homEquiv_comp_cosliceMap, Category.assoc, ← simplicialNerveMap_comp, collageMap_comp h]

/-- The identity of a simplicial copresheaf induces the identity on its elements. -/
lemma elementsMap_eq_id {φ : Hom M M} (h : ∀ X, φ.app X = 𝟙 _) : φ.elementsMap = 𝟙 _ := by
  have : φ.collageMap = EnrichedFunctor.id SSet _ := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans ?_
    rcases x with _ | X <;> rcases y with _ | Y
    · rfl
    · exact h Y
    · rfl
    · rfl
  refine M.isPullback_elements.hom_ext (coslice.hom_ext ?_) (by simp)
  rw [elementsMap_ι, homEquiv_comp_cosliceMap, this, simplicialNerveMap_id, Category.comp_id,
    Category.id_comp]

/-- **Pointwise weak homotopy equivalences of Kan-valued copresheaves preserve and detect universal
elements.** -/
theorem isInitialVertex_elementsMap_app_iff (φ : Hom M N) (hM : ∀ X, SSet.KanComplex (M.obj X))
    (hN : ∀ X, SSet.KanComplex (N.obj X)) (h : ∀ X, IsWeakHomotopyEquivalence (φ.app X))
    (z : M.elements _⦋0⦌) :
    IsInitialVertex (φ.elementsMap.app _ z) ↔ IsInitialVertex z := by
  have h₁ : (pathSpace.const φ).elementsMap ≫ (pathSpace.source φ).elementsMap = 𝟙 _ := by
    rw [elementsMap_comp_of_app (ω := { app _ := 𝟙 _ }) (pathSpace.const_app_source φ)]
    exact elementsMap_eq_id fun _ ↦ rfl
  have h₂ : (pathSpace.const φ).elementsMap ≫ (pathSpace.target φ).elementsMap = φ.elementsMap :=
    elementsMap_comp_of_app (pathSpace.const_app_target φ)
  rw [← h₂, NatTrans.comp_app_apply, isInitialVertex_app_iff_of_rlp_monomorphisms
      (rlp_elementsMap _ (pathSpace.rlp_target hM hN h)),
    ← isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_elementsMap _ (pathSpace.rlp_source hN)),
    ← NatTrans.comp_app_apply, h₁, NatTrans.id_app, types_id_apply]

end SimplicialCopresheaf.Hom

open SimplicialCopresheaf

/-- **Universal arrows of simplicial functors**, in terms of mapping spaces. Let `m : X ⟶ Φ S` be a
morphism such that the maps `Hom(S, Y) ⟶ Hom(X, Φ Y)` are weak homotopy equivalences. Then the comma
simplicial set of the functor `N(Φ)` of simplicial nerves under `X` has an initial vertex over
`S`. -/
theorem SimplicialNerve.exists_isInitialVertex_comma_of_isWeakHomotopyEquivalence
    (Φ : EnrichedFunctor SSet.{v} D C) [∀ Y Z : D, SSet.KanComplex (Y ⟶[SSet] Z)]
    {X : C} (hX : ∀ Y, SSet.KanComplex (X ⟶[SSet] Φ.obj Y)) {S : D} (m : X ⟶ Φ.obj S)
    (h : ∀ Y, IsWeakHomotopyEquivalence (Φ.map S Y ≫ eHomWhiskerRight SSet m (Φ.obj Y))) :
    ∃ z : (comma (simplicialNerveMap Φ) ((vertexEquiv C).symm X)) _⦋0⦌,
      IsInitialVertex z ∧ (comma.π _ _).app _ z = (vertexEquiv D).symm S := by
  let φ := commaCopresheafMap Φ m
  have hz := isInitialVertex_elementsVertex_idHom S
  refine ⟨(toComma Φ X).app _ (φ.elementsMap.app _ (elementsVertex (Collage.idHom S))), ?_, ?_⟩
  · rw [isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_toComma Φ X),
      φ.isInitialVertex_elementsMap_app_iff (fun Y ↦ inferInstanceAs
        (SSet.KanComplex (S ⟶[SSet] Y))) hX h]
    exact hz
  · rw [← NatTrans.comp_app_apply, toComma_π, ← NatTrans.comp_app_apply, φ.elementsMap_π,
      elementsπ_app_elementsVertex]

end CategoryTheory
