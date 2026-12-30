/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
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

* `SSet.isUniversalArrow_comp_iff`, `SSet.IsUniversalArrow.of_fullyFaithful`: universal arrows and
  fully faithful functors.
* `CategoryTheory.Bicategory.Adjunction.isIso_mapClass_comp_precompClass_of_isUniversalArrow`
* `CategoryTheory.Bicategory.Adjunction.isInitialVertex_comma_of_isUniversalArrow`
* `SSet.comma.isUniversalArrow_of_isInitialVertex`
* `SSet.RelativeAdjunction.isUniversalArrow_of_isIso`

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
    (φ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d₁) (hφ : IsIso φ)
    (h : homMk m ≫ (mapHomotopyCategory R).map φ = homMk m₁) : IsUniversalArrow R m₁ := by
  intro d'
  refine (congrArg Function.Bijective (funext fun ψ ↦ ?_)).mp
    ((hm d').comp ((isIso_iff_coyoneda_map_bijective φ).1 inferInstance (HomotopyCategory.mk d')))
  refine (congrArg (homMk m ≫ ·) ((mapHomotopyCategory R).map_comp φ ψ)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (mapHomotopyCategory R).map ψ) h)

/-- An arrow is universal if its composite with an equivalence is universal. -/
lemma IsUniversalArrow.of_isEquivalence_comp {C D : SSet.{u}} [C.Quasicategory] {R : D ⟶ C}
    {c c' : C _⦋0⦌} {d : D _⦋0⦌} {m : Edge c' (R.app _ d)} {m' : Edge c (R.app _ d)}
    (hm : IsUniversalArrow R m') {θ : Edge c c'} (hθ : θ.IsEquivalence)
    (h : homMk θ ≫ homMk m = homMk m') : IsUniversalArrow R m := by
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hθ
  intro d'
  have hθ' := (isIso_iff_coyoneda_map_bijective (homMk θ)).1 this (HomotopyCategory.mk (R.app _ d'))
  refine (Function.Bijective.of_comp_iff' hθ' _).1 ?_
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp (hm d')
  exact (congrArg (· ≫ (mapHomotopyCategory R).map φ) h).symm.trans (Category.assoc _ _ _)

section FullyFaithful

variable {C C' D D' : SSet.{u}}

/-- Universal arrows are preserved and reflected by fully faithful functors of the target. -/
lemma isUniversalArrow_comp_iff [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory] {R : D ⟶ C}
    (i : C ⟶ C') [IsFullyFaithful i] {c : C _⦋0⦌} {d : D _⦋0⦌} (η : Edge c (R.app _ d)) :
    IsUniversalArrow (R ≫ i) (η.map i) ↔ IsUniversalArrow R η := by
  have := IsFullyFaithful.faithful_mapHomotopyCategory i
  have := IsFullyFaithful.full_mapHomotopyCategory i
  refine forall_congr' fun d' ↦ ?_
  have h : (fun φ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d' ↦
      homMk (η.map i) ≫ (mapHomotopyCategory (R ≫ i)).map φ) =
      (fun f : HomotopyCategory.mk c ⟶ HomotopyCategory.mk (R.app _ d') ↦
        (mapHomotopyCategory i).map f) ∘
        fun φ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d' ↦
          homMk η ≫ (mapHomotopyCategory R).map φ := by
    funext φ
    obtain ⟨φ, rfl⟩ := homMk_surjective φ
    exact ((mapHomotopyCategory i).map_comp (homMk η) (homMk (φ.map R))).symm
  exact (congrArg Function.Bijective h).to_iff.trans
    (Function.Bijective.of_comp_iff' ⟨(mapHomotopyCategory i).map_injective,
      (mapHomotopyCategory i).map_surjective⟩ _)

/-- A universal arrow to a value of `R` at an object of a full subcategory is universal for the
restriction of `R`. -/
lemma IsUniversalArrow.precomp [D.Quasicategory] [D'.Quasicategory] {R : D ⟶ C} (j : D' ⟶ D)
    [IsFullyFaithful j] {c : C _⦋0⦌} {d : D' _⦋0⦌} {η : Edge c (R.app _ (j.app _ d))}
    (hη : IsUniversalArrow R η) : IsUniversalArrow (j ≫ R) η := by
  have := IsFullyFaithful.faithful_mapHomotopyCategory j
  have := IsFullyFaithful.full_mapHomotopyCategory j
  intro d'
  have h : (fun φ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d' ↦
      homMk η ≫ (mapHomotopyCategory (j ≫ R)).map φ) =
      (fun φ : HomotopyCategory.mk (j.app _ d) ⟶ HomotopyCategory.mk (j.app _ d') ↦
        homMk η ≫ (mapHomotopyCategory R).map φ) ∘ (mapHomotopyCategory j).map := by
    funext φ
    obtain ⟨φ, rfl⟩ := homMk_surjective φ
    rfl
  exact (congrArg Function.Bijective h).mpr
    ((hη _).comp ⟨(mapHomotopyCategory j).map_injective, (mapHomotopyCategory j).map_surjective⟩)

/-- Universal arrows for a functor `R` between quasicategories give universal arrows for its
restriction `R'` to full subcategories. -/
lemma IsUniversalArrow.of_fullyFaithful [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    [D'.Quasicategory] {R : D ⟶ C} {R' : D' ⟶ C'} {i : C' ⟶ C} {j : D' ⟶ D} [IsFullyFaithful i]
    [IsFullyFaithful j] (w : R' ≫ i = j ≫ R) {c : C' _⦋0⦌} {d : D' _⦋0⦌}
    {η : Edge (i.app _ c) (R.app _ (j.app _ d))} (hη : IsUniversalArrow R η)
    {η' : Edge c (R'.app _ d)} (h : (η'.map i).edge = η.edge) : IsUniversalArrow R' η' := by
  rw [← isUniversalArrow_comp_iff i]
  suffices ∀ (S : D' ⟶ C) (_ : S = j ≫ R) (θ : Edge (i.app _ c) (S.app _ d))
      (_ : θ.edge = η.edge), IsUniversalArrow S θ from this _ w (η'.map i) h
  rintro S rfl θ hθ
  obtain rfl : θ = η := Edge.ext hθ
  exact hη.precomp j

end FullyFaithful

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

/-- An initial vertex of a comma quasicategory is a universal arrow. -/
theorem comma.isUniversalArrow_of_isInitialVertex {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {i : A ⟶ B} {b : B _⦋0⦌} {z : (comma i b) _⦋0⦌}
    (hz : (comma i b).IsInitialVertex z) : IsUniversalArrow i (comma.leg z) := by
  intro a
  constructor
  · intro φ φ' h
    obtain ⟨f, rfl⟩ := homMk_surjective φ
    obtain ⟨f', rfl⟩ := homMk_surjective φ'
    obtain ⟨m, hm⟩ : ∃ m : B.Edge b (i.app _ a), homMk m = homMk (comma.leg z) ≫
      homMk (f.map i) := homMk_surjective _
    obtain ⟨w, rfl, hw⟩ := comma.exists_leg_edge_eq a m
    obtain rfl : comma.leg w = m := Edge.ext hw
    obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hm.symm
    obtain ⟨τ'⟩ := (homMk_comp_homMk_eq_iff (comma.leg z) (f'.map i) _).1 (h.symm.trans hm.symm)
    obtain ⟨e, he⟩ := comma.exists_edge_of_compStruct f τ
    obtain ⟨e', he'⟩ := comma.exists_edge_of_compStruct f' τ'
    obtain rfl : e.map (comma.π i b) = f := Edge.ext he
    obtain rfl : e'.map (comma.π i b) = f' := Edge.ext he'
    exact congrArg (mapHomotopyCategory (comma.π i b)).map
      (hz.isInitialMk.hom_ext (homMk e) (homMk e'))
  · intro ψ
    obtain ⟨m, rfl⟩ := homMk_surjective ψ
    obtain ⟨w, rfl, hw⟩ := comma.exists_leg_edge_eq a m
    obtain rfl : comma.leg w = m := Edge.ext hw
    obtain ⟨e⟩ := hz.nonempty_edge w
    exact ⟨homMk (e.map (comma.π i b)), homMk_comp_homMk (comma.legCompStruct e)⟩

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

/-- An arrow `c ⟶ R d` is universal if the corresponding arrow `L c ⟶ d` is an equivalence. -/
lemma isUniversalArrow_of_isIso {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌} (η : Edge c (R.hom.app _ d))
    (h : IsIso ((adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c)
      (HomotopyCategory.mk d)).symm (homMk η))) : IsUniversalArrow R.hom η := by
  obtain ⟨u, hu⟩ : ∃ u : Edge c (R.hom.app _ (L.hom.app _ c)),
      homMk u = adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) := homMk_surjective _
  refine IsUniversalArrow.comp_isIso (adj.isUniversalArrow_unit hu.symm) _ h (.trans ?_
    ((adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c)
      (HomotopyCategory.mk d)).apply_symm_apply (homMk η)))
  refine .trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm
  rw [hu]
  rfl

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

namespace SSet.RelativeAdjunction

variable {C D S : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ S} {q : D ⟶ S}
  (A : RelativeAdjunction p q)

/-- An arrow `η : c ⟶ R d` is universal if the composite `L c ⟶ L R d ⟶ d` of its image with the
counit is an equivalence. -/
lemma isUniversalArrow_of_isIso (h : ∀ c, IsIso (A.zigzag c)) {c : C _⦋0⦌} {d : D _⦋0⦌}
    (η : Edge c (A.right.app _ d))
    (hη : IsIso (homMk (η.map A.left) ≫ homMk (A.counit.component d))) :
    IsUniversalArrow A.right η := by
  refine (A.adjunction h).isUniversalArrow_of_isIso (D := ⟨D, inferInstance⟩) η ?_
  refine (congrArg (fun φ ↦ IsIso φ) ((Adjunction.homEquiv_counit _ _ _ _).trans
    (congrArg (homMk (η.map A.left) ≫ ·) ?_))).mpr hη
  exact A.mapHomotopyCategory_adjunction_counit_app h d

end SSet.RelativeAdjunction
