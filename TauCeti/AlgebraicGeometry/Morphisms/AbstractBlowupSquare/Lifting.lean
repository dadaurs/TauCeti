/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare

import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Lifting morphisms through an abstract blowup square

Let `f : X ⟶ Y` and `i : Z ⟶ Y` be the two morphisms to the base of an abstract blowup square.
Over the complement of the image of `i` the morphism `f` is an isomorphism, so a morphism
`T ⟶ Y` whose image does not meet `Z` lifts uniquely to `X`. For the spectrum of a valuation ring
it is enough that the generic point is not mapped into `Z`, since `f` is proper. So the
valuation rings over `Y` that do not lift to `X` all lie over `Z`.

For computations with sections on affine opens, uniqueness of lifts is also given in terms of
rings. Let `s : T ⟶ X` be a morphism from an affine scheme and `U` an affine open of `X`. Then two
ring homomorphisms `Γ(X, U) →+* κ` and `Γ(T, ⊤) →+* κ` that agree over the base factor through one
homomorphism `Γ(T, s ⁻¹ᵁ U) →+* κ`, provided that a function vanishing on `Z` becomes invertible
in `κ`: they define two `κ`-points of `X` with the same image in `Y`, and this image does not
meet `Z`.

## Main results

* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.hom_ext_of_disjoint`,
  `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.exists_lift_of_disjoint`: uniqueness and
  existence of the lift to `X` of a morphism to `Y` whose image does not meet `Z`.
* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.exists_lift_of_valuationRing`: a `V`-point of
  `Y`, for a valuation ring `V`, lifts to `X` if its generic point does not lie in `Z`.
* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.exists_ringHom_comp_eq`: ring homomorphisms on
  `Γ(X, U)` and on `Γ(T, ⊤)` factor through one ring homomorphism on `Γ(T, s ⁻¹ᵁ U)`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 2.
* The Stacks Project, Tag 01KF, the valuative criterion for universal closedness.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare

variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- **Uniqueness of lifts away from the centre.** In an abstract blowup square, two morphisms
`a b : T ⟶ X` with the same composite to `Y` are equal if the image of this composite does not
meet the image of `i`. -/
theorem hom_ext_of_disjoint (h : IsAbstractBlowupSquare e q f i) {T : Scheme.{u}} {a b : T ⟶ X}
    (hab : a ≫ f = b ≫ f) (hd : Disjoint (Set.range (a ≫ f)) (Set.range i)) : a = b := by
  have hr := hd.subset_compl_right.trans h.compl_range_subset_isoLocus
  rw [f.eq_liftOfRangeSubsetIsoLocus hr a rfl, f.eq_liftOfRangeSubsetIsoLocus hr b hab.symm]

/-- **Existence of lifts away from the centre.** In an abstract blowup square, a morphism
`t : T ⟶ Y` whose image does not meet the image of `i` lifts to `X`. The lift is unique by
`TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.hom_ext_of_disjoint`. -/
theorem exists_lift_of_disjoint (h : IsAbstractBlowupSquare e q f i) {T : Scheme.{u}} (t : T ⟶ Y)
    (hd : Disjoint (Set.range t) (Set.range i)) : ∃ s : T ⟶ X, s ≫ f = t :=
  ⟨f.liftOfRangeSubsetIsoLocus t (hd.subset_compl_right.trans h.compl_range_subset_isoLocus),
    f.liftOfRangeSubsetIsoLocus_comp t _⟩

/-- **Lifting valuation rings.** In an abstract blowup square, a morphism from the spectrum of a
valuation ring to `Y` that maps the generic point outside the image of `i` lifts to `X`. The
closed point may be mapped into the image of `i`. -/
theorem exists_lift_of_valuationRing (h : IsAbstractBlowupSquare e q f i) {V : Type u} [CommRing V]
    [IsDomain V] [ValuationRing V] (b : Spec (.of V) ⟶ Y)
    (hb : b (⊥ : PrimeSpectrum V) ∉ Set.range i) : ∃ s : Spec (.of V) ⟶ X, s ≫ f = b := by
  have := h.isProper
  let j : Spec (.of (FractionRing V)) ⟶ Spec (.of V) :=
    Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))
  have hj (x : PrimeSpectrum (FractionRing V)) : j x = (⊥ : PrimeSpectrum V) :=
    PrimeSpectrum.ext <| (PrimeSpectrum.comap_asIdeal _ x).trans <| by
      simp [Ideal.eq_bot_of_prime, ← RingHom.ker_eq_comap_bot]
  -- lift the generic point, then use the valuative criterion for the proper morphism `f`
  obtain ⟨t, ht⟩ := h.exists_lift_of_disjoint (j ≫ b) <| Set.disjoint_left.mpr <| by
    rintro _ ⟨x, rfl⟩
    rwa [Scheme.Hom.comp_apply, hj x]
  obtain ⟨⟨l⟩⟩ := UniversallyClosed.valuativeCriterion_existence f
    { R := V, K := FractionRing V, i₁ := t, i₂ := b, commSq := ⟨ht⟩ }
  exact ⟨l.l, l.fac_right⟩

/-- If a function `z` on an affine open `V` of `Y` vanishes on `Z` and becomes invertible under
`φ : Γ(Y, V) ⟶ κ`, then the image of the morphism `Spec κ ⟶ Y` given by `φ` does not meet the image
of `Z`. -/
private theorem disjoint_range_SpecMap_comp_fromSpec {κ : CommRingCat.{u}} (i : Z ⟶ Y)
    {V : Y.Opens} (hV : IsAffineOpen V) (φ : Γ(Y, V) ⟶ κ) {z : Γ(Y, V)} (hz : i.app V z = 0)
    (hφ : IsUnit (φ z)) : Disjoint (Set.range (Spec.map φ ≫ hV.fromSpec)) (Set.range i) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨w, hw⟩
  have hx : x ∈ Spec.map φ ⁻¹ᵁ hV.fromSpec ⁻¹ᵁ Y.basicOpen z := by
    rw [hV.fromSpec_preimage_basicOpen]
    exact fun hx ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hφ)
  have hw' : w ∈ i ⁻¹ᵁ Y.basicOpen z := by
    rw [Scheme.Hom.mem_preimage, hw]
    exact hx
  rwa [Scheme.preimage_basicOpen, hz, Scheme.basicOpen_zero] at hw'

/-- **Uniqueness of lifts away from the centre, on rings of sections.** Consider an abstract blowup
square, affine opens `V₀` of `Y` and `U` of `X` with `f(U) ⊆ V₀`, and a morphism `s : T ⟶ X` from an
affine scheme whose composite with `f` lands in `V₀`. Let `α : Γ(X, U) →+* κ` and
`β : Γ(T, ⊤) →+* κ` be ring homomorphisms that agree on `Γ(Y, V₀)`. If some function `z` on `V₀`
that vanishes on `Z` becomes invertible in `κ`, then `α` and `β` factor through one ring
homomorphism `Γ(T, s ⁻¹ᵁ U) →+* κ`. -/
theorem exists_ringHom_comp_eq (h : IsAbstractBlowupSquare e q f i) {V₀ : Y.Opens}
    (hV₀ : IsAffineOpen V₀) {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V₀)
    {T : Scheme.{u}} [IsAffine T] (s : T ⟶ X) (hT : ⊤ ≤ (s ≫ f) ⁻¹ᵁ V₀) {κ : Type u} [CommRing κ]
    (α : Γ(X, U) →+* κ) (β : Γ(T, ⊤) →+* κ)
    (hαβ : α.comp (f.appLE V₀ U hUV).hom = β.comp ((s ≫ f).appLE V₀ ⊤ hT).hom)
    {z : Γ(Y, V₀)} (hz : i.app V₀ z = 0) (hzα : IsUnit (α (f.appLE V₀ U hUV z))) :
    ∃ γ : Γ(T, s ⁻¹ᵁ U) →+* κ, γ.comp (s.app U).hom = α ∧
      γ.comp (T.presheaf.map (homOfLE le_top).op).hom = β := by
  -- the points of `X` and of `T` given by `α` and `β` have the same image in `Y`
  have hT' := isAffineOpen_top T
  let a : Spec (.of κ) ⟶ X := Spec.map (CommRingCat.ofHom α) ≫ hU.fromSpec
  let b : Spec (.of κ) ⟶ T := Spec.map (CommRingCat.ofHom β) ≫ hT'.fromSpec
  have haf : a ≫ f = Spec.map (f.appLE V₀ U hUV ≫ CommRingCat.ofHom α) ≫ hV₀.fromSpec := by
    rw [Spec.map_comp, Category.assoc, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec]
  have hbf : b ≫ s ≫ f =
      Spec.map ((s ≫ f).appLE V₀ ⊤ hT ≫ CommRingCat.ofHom β) ≫ hV₀.fromSpec := by
    rw [Spec.map_comp, Category.assoc, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec]
  have hφ : f.appLE V₀ U hUV ≫ CommRingCat.ofHom α =
      (s ≫ f).appLE V₀ ⊤ hT ≫ CommRingCat.ofHom β := CommRingCat.hom_ext hαβ
  have hd : Disjoint (Set.range (a ≫ f)) (Set.range i) :=
    haf ▸ disjoint_range_SpecMap_comp_fromSpec i hV₀ _ hz hzα
  -- so the point of `T` lies over that of `X`, and hence in `s ⁻¹ᵁ U`
  have hab : a = b ≫ s := h.hom_ext_of_disjoint (by rw [haf, hφ, ← hbf, Category.assoc b]) hd
  have ha : ⊤ ≤ a ⁻¹ᵁ U := fun x _ ↦ hU.range_fromSpec.subset ⟨_, rfl⟩
  have hb : ⊤ ≤ b ⁻¹ᵁ s ⁻¹ᵁ U := by rwa [hab] at ha
  -- pulling functions on an affine open back along the point given by `χ` is applying `χ`
  have key {W : Scheme.{u}} {O : W.Opens} (hO : IsAffineOpen O) (χ : Γ(W, O) ⟶ .of κ)
      (hχ : ⊤ ≤ (Spec.map χ ≫ hO.fromSpec) ⁻¹ᵁ O) :
      (Spec.map χ ≫ hO.fromSpec).appLE O ⊤ hχ ≫ (Scheme.ΓSpecIso (.of κ)).hom = χ := by
    rw [Scheme.Hom.appLE_ΓSpecIso_hom_naturality hO.fromSpec χ rfl hO.fromSpec_preimage_self.ge,
      hO.fromSpec_appLE_self, Iso.inv_hom_id, Category.id_comp]
  refine ⟨(b.appLE (s ⁻¹ᵁ U) ⊤ hb ≫ (Scheme.ΓSpecIso (.of κ)).hom).hom, ?_, ?_⟩
  · rw [← CommRingCat.hom_comp, ← Category.assoc, ← Scheme.Hom.comp_appLE b s U ⊤ hb]
    simp only [← hab]
    exact congr(($(key hU (CommRingCat.ofHom α) ha)).hom)
  · rw [← CommRingCat.hom_comp, ← Category.assoc, Scheme.Hom.map_appLE]
    exact congr(($(key hT' (CommRingCat.ofHom β) le_top)).hom)

end TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare
