/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Bifunctor
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Comparison

/-!
# Universal arrows to a right adjoint

Let `L ⊣ R` be an adjunction of quasicategories. An arrow `m : c ⟶ R d` which is universal in the
homotopy categories is a composite of the unit with an equivalence `L c ⟶ d`. We deduce that it is
universal in the sense of quasicategories: precomposition with `m` identifies the mapping spaces
`Map(d, d')` and `Map(c, R d')`, and `m` is an initial vertex of the comma quasicategory.

## Main results

* `CategoryTheory.Bicategory.Adjunction.isIso_mapClass_comp_precompClass_of_isUniversalArrow`
* `CategoryTheory.Bicategory.Adjunction.isInitialVertex_comma_of_isUniversalArrow`

## References

* J. Lurie, *Higher Topos Theory*, §5.2.2.
-/

public section

universe u

open CategoryTheory Simplicial SSet SSet.QCat SSet.HomotopyCategory SSet.rightMappingSpace

namespace SSet

/-- The composite of a universal arrow with the image of an equivalence is a universal arrow. -/
lemma IsUniversalArrow.comp_isIso {C D : SSet.{u}} {R : D ⟶ C} {c : C _⦋0⦌} {d d₁ : D _⦋0⦌}
    {m : Edge c (R.app _ d)} (hm : IsUniversalArrow R m) {m₁ : Edge c (R.app _ d₁)}
    (φ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d₁) [IsIso φ]
    (h : homMk m ≫ (mapHomotopyCategory R).map φ = homMk m₁) : IsUniversalArrow R m₁ := by
  intro d'
  refine (congrArg Function.Bijective (funext fun ψ ↦ ?_)).mp
    ((hm d').comp ((isIso_iff_coyoneda_map_bijective φ).1 inferInstance (HomotopyCategory.mk d')))
  refine (congrArg (homMk m ≫ ·) ((mapHomotopyCategory R).map_comp φ ψ)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (mapHomotopyCategory R).map ψ) h)

private lemma comma.exists_isEquivalence {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {i : A ⟶ B} {b : B _⦋0⦌} {v w : (comma i b) _⦋0⦌} {a : A _⦋0⦌} (hv : (comma.π i b).app _ v = a)
    {u : B.Edge b (i.app _ a)} (hu : (comma.leg v).edge = u.edge)
    {f : A.Edge a ((comma.π i b).app _ w)} (hf : f.IsEquivalence)
    (h : homMk u ≫ homMk (f.map i) = homMk (comma.leg w)) :
    ∃ e : (comma i b).Edge v w, e.IsEquivalence := by
  subst hv
  obtain rfl : comma.leg v = u := Edge.ext hu
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 h
  obtain ⟨e, he⟩ := comma.exists_edge_of_compStruct f τ
  exact ⟨e, (Edge.isEquivalence_map_iff_of_leftFibration (comma.π i b) e).1
    ((Edge.isEquivalence_iff_of_edge_eq he).2 hf)⟩

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {L : C ⟶ D} {R : D ⟶ C} (adj : Bicategory.Adjunction L R)

/-- The unit of an adjunction is a universal arrow. -/
lemma isUniversalArrow_unit {c : C.obj _⦋0⦌} {u : Edge c (R.hom.app _ (L.hom.app _ c))}
    (hu : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = homMk u) :
    IsUniversalArrow R.hom u := by
  intro d
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp
    (adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c) (HomotopyCategory.mk d)).bijective
  exact (Adjunction.homEquiv_unit _ _ _ _).trans
    (congrArg (· ≫ (SSet.mapHomotopyCategory R.hom).map φ) hu)

include adj in
/-- Precomposition with a universal arrow `c ⟶ R d` identifies the mapping spaces out of `d` with
the mapping spaces from `c` to the values of `R`. -/
theorem isIso_mapClass_comp_precompClass_of_isUniversalArrow {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    {m : Edge c (R.hom.app _ d)} (hm : IsUniversalArrow R.hom m) (d' : D.obj _⦋0⦌) :
    IsIso (mapClass d d' R.hom ≫ precompClass (R.hom.app _ d') (homMk m)) := by
  obtain ⟨u, hu⟩ : ∃ u : Edge c (R.hom.app _ (L.hom.app _ c)),
      homMk u = adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) := homMk_surjective _
  obtain ⟨θ, hθ, h⟩ := adj.exists_isEquivalence_of_isUniversalArrow hm hu.symm
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hθ
  have h₁ : IsIso (mapClass (L.hom.app _ c) d' R.hom ≫
      precompClass (R.hom.app _ d') (homMk u)) := by
    rw [mapClass_def, precompClass_homMk, ← SpacesΔ.homotopyClass_comp,
      SpacesΔ.isIso_homotopyClass_iff]
    exact adj.isWeakHomotopyEquivalence_map_comp_precomp c d' u hu.symm
  have h₂ := mapClass_precompClass d' R.hom (homMk θ)
  rw [← h, precompClass_comp]
  refine (congrArg (fun φ ↦ IsIso φ) ?_).mp (IsIso.comp_isIso (f := precompClass d' (homMk θ))
    (h := mapClass (L.hom.app _ c) d' R.hom ≫ precompClass (R.hom.app _ d') (homMk u)))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ precompClass (R.hom.app _ d') (homMk u)) h₂.symm).trans
    (Category.assoc _ _ _)

include adj in
/-- A universal arrow to a right adjoint is an initial vertex of the comma quasicategory. -/
theorem isInitialVertex_comma_of_isUniversalArrow {c : C.obj _⦋0⦌}
    {z : (comma R.hom c) _⦋0⦌} (hz : IsUniversalArrow R.hom (comma.leg z)) :
    (comma R.hom c).IsInitialVertex z := by
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 C) (g := L ≫ R) adj.unit
  have hu := adj.mapHomotopyCategory_unit_app_eq_component H hH c
  obtain ⟨θ, hθ, h⟩ := adj.exists_isEquivalence_of_isUniversalArrow hz hu
  obtain ⟨z₀, hz₀, he₀, hl₀⟩ := adj.exists_isInitialVertex_comma_of_unit c (H.component c) (by
    rw [← hH]
    symm
    exact Homotopy.homotopyCategoryMap₂_homotopyClass₂_app (f := 𝟙 C) (g := L ≫ R) H c)
  obtain ⟨e, he⟩ := comma.exists_isEquivalence he₀ (u := H.component c) (by
    rw [← hl₀, comma.leg_edge, slice.leg_edge, comma.objEquiv_cone_coe]) hθ h
  exact he.isInitialVertex_iff.1 hz₀

end CategoryTheory.Bicategory.Adjunction
