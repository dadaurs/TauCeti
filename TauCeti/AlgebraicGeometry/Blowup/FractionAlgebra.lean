/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.AlgebraicGeometry.Blowup.Modification
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.Algebra.Ring.Hom
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# One blowup dominates finitely many fraction algebras

Let `A` be a domain with fraction field `K`, and let `D j = A[a/b j : a ∈ a j]`, `j ∈ ι`, be
finitely many finitely generated `A`-subalgebras of `K`, each with an element `h j`. Put
`I = ∏ j, (b j, a j)` and `Y = Bl_I (Spec A)`. The local rings of the integral scheme `Y` are
subrings of its function field, which contains `K`, and the loci

`Y j = {y | D j ⊆ 𝒪_{Y,y} and h j is a unit of 𝒪_{Y,y}}`

are open and carry morphisms `Y j ⟶ Spec (D j)[1/h j]` over `Spec A`. If every valuation subring
`V` of `K` containing `A` contains some `D j` with `h j` a unit of `V`, then the `Y j` cover `Y`.
This is the step of the refinement of a finite type v-cover of a Noetherian domain by an fppf
cover of a blowup in which the finitely many local models are spread out over one blowup.

The openness and the morphisms need no blowup: they hold on every integral scheme `X` over
`Spec A`, for every finitely generated `A`-algebra `D` with a ring homomorphism to the function
field of `X` (`AlgebraicGeometry.Scheme.isOpen_fractionLocus`,
`AlgebraicGeometry.Scheme.exists_hom_Spec_away_of_subset_fractionLocus`), in particular on every
integral scheme dominating `Spec A`, for the subalgebras of `K`
(`AlgebraicGeometry.Scheme.Hom.fractionOpens`). The blowup `Y` is such a scheme
(`AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_blowup`,
`AlgebraicGeometry.Scheme.IdealSheafData.isDominant_blowupToBase_of_support_ne_top`). These
statements rest on the fact that a rational function which is regular at every point of an open
subset is a section over it
(`TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range`).

The covering uses only that every ideal `(b j, a j)` becomes an effective Cartier divisor on `X`
(`AlgebraicGeometry.Scheme.exists_mem_fractionLocus_of_isEffectiveCartier`). A point `x` of `X`
has its local ring dominated by a valuation subring `W` of the function field. For the index `j`
provided by the restriction of `W` to `K`, all the quotients `a / b j` lie in `W`, so the
generator of the principal ideal `(b j, a j) 𝒪_{X,x}` is `b j` times a unit of `W` lying in
`𝒪_{X,x}`, which is a unit of `𝒪_{X,x}` by domination. Hence `b j` divides the elements of `a j`
in `𝒪_{X,x}`. No description of the charts of the blowup is needed.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.baseToFunctionField`: the homomorphism from `A` to the function
  field of an integral scheme over `Spec A`.
* `AlgebraicGeometry.Scheme.fractionLocus`: the locus of the points `x` such that a homomorphism
  `ψ : D →+* K(X)` takes its values in `𝒪_{X,x}` and `ψ h` is a unit of `𝒪_{X,x}`.
* `AlgebraicGeometry.Scheme.Hom.fractionRingToFunctionField`: the embedding of the fraction field
  of a domain `A` into the function field of an integral scheme dominating `Spec A`.
* `AlgebraicGeometry.Scheme.Hom.fractionOpens`: for such a scheme, a finitely generated subalgebra
  `D` of the fraction field and `h` in `D`, the open locus `{x | D ⊆ 𝒪_{X,x}, h ∈ 𝒪_{X,x}ˣ}`.

## Main results

* `AlgebraicGeometry.Scheme.isOpen_setOf_mem_range_algebraMap_stalk`: the points of an integral
  scheme at which a rational function is regular form an open subset.
* `AlgebraicGeometry.Scheme.isOpen_fractionLocus`: fraction loci of finitely generated algebras
  are open.
* `AlgebraicGeometry.Scheme.exists_hom_Spec_away_of_subset_fractionLocus` and
  `AlgebraicGeometry.Scheme.Hom.exists_hom_fractionOpens_Spec_away`: the fraction locus of `D`
  and `h` maps to `Spec D[1/h]` over the base.
* `AlgebraicGeometry.Scheme.exists_mem_fractionLocus_of_isEffectiveCartier` and
  `AlgebraicGeometry.Scheme.Hom.iSup_fractionOpens_eq_top_of_isEffectiveCartier`: the fraction
  loci cover an integral scheme on which the ideals `(b j, a j)` become effective Cartier
  divisors.
* `AlgebraicGeometry.exists_iSup_opens_blowup_eq_top_and_hom_Spec_away`: the open cover of the
  blowup of `Spec A` along `∏ j, (b j, a j)`.
* `AlgebraicGeometry.exists_ideal_iSup_opens_blowup_eq_top_and_hom_Spec_away`: for finitely
  generated subalgebras `D j` of `K`, there is a nonzero finitely generated ideal whose blowup
  has such a cover.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Section 2.
* O. Zariski, P. Samuel, *Commutative Algebra II*, Chapter VI, Section 17.
-/

public section

open CategoryTheory TopologicalSpace

universe u

section Algebra

/-- Let `O` be a local ring with a homomorphism to a field `L` whose image is dominated by a
valuation subring `W` of `L`. An element of `O` whose image is a unit of `W` is a unit of `O`. -/
theorem IsLocalRing.isUnit_of_valuation_eq_one {O L : Type*} [CommRing O] [IsLocalRing O]
    [Field L] {i : O →+* L} {W : ValuationSubring L}
    (hW : LocalSubring.range i ≤ W.toLocalSubring) {c : O} (hc : W.valuation (i c) = 1) :
    IsUnit c := by
  obtain ⟨hle, hloc⟩ := hW
  have h1 : IsUnit (Subring.inclusion hle ⟨i c, c, rfl⟩) :=
    (W.valuation_eq_one_iff ⟨i c, hle ⟨c, rfl⟩⟩).2 hc
  obtain ⟨⟨_, e, rfl⟩, he⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit _ h1)
  have he' : i (c * e) = 1 := by simpa using congrArg Subtype.val he
  -- `1 - c * e` lies in the kernel of `i`, so it is not a unit, and `c * e` is one
  refine isUnit_of_mul_isUnit_left (y := e) (by_contra fun hn ↦ ?_)
  have hu := (IsLocalRing.isUnit_or_isUnit_one_sub_self (c * e)).resolve_left hn
  exact (hu.map i).ne_zero (by rw [map_sub, he', map_one, sub_self])

/-- Let `O` be a local ring with a homomorphism to a field `L` whose image is dominated by a
valuation subring `W` of `L`. Let `S` be a subset of `O` generating a principal ideal, and `b` an
element of `S` with nonzero image in `L` such that all the quotients `x / b`, `x ∈ S`, lie in `W`.
Then `b` divides every element of `S` in `O`, that is, `b` generates the ideal. -/
theorem IsLocalRing.dvd_of_span_eq_span_singleton_of_div_mem {O L : Type*} [CommRing O]
    [IsLocalRing O] [Field L] {i : O →+* L} {W : ValuationSubring L}
    (hW : LocalSubring.range i ≤ W.toLocalSubring) {S : Set O} {g : O}
    (hS : Ideal.span S = Ideal.span {g}) {b : O} (hb : b ∈ S) (hib : i b ≠ 0)
    (h : ∀ x ∈ S, i x / i b ∈ W) {x : O} (hx : x ∈ S) : b ∣ x := by
  have hiW (r : O) : i r ∈ W := hW.1 ⟨r, rfl⟩
  have hspan : ∀ z ∈ Ideal.span S, i z / i b ∈ W := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simp [W.zero_mem]
    | add y z _ _ hy hz => simpa [add_div] using W.add_mem _ _ hy hz
    | smul r z _ hz => simpa [mul_div_assoc] using W.mul_mem _ _ (hiW r) hz
  have hg : i g / i b ∈ W := hspan g (hS ▸ Ideal.mem_span_singleton_self g)
  -- write `b = g * d`; then `d` is a unit of `W`, with inverse `g / b`, hence a unit of `O`
  obtain ⟨d, rfl⟩ : g ∣ b := Ideal.mem_span_singleton.1 (hS ▸ Ideal.subset_span hb)
  have h1 : i d * (i g / i (g * d)) = 1 := by
    rw [← mul_div_assoc, mul_comm, ← map_mul, div_self hib]
  obtain ⟨u, rfl⟩ : IsUnit d := IsLocalRing.isUnit_of_valuation_eq_one hW
    ((W.valuation_eq_one_iff_mem_and_inv_mem (left_ne_zero_of_mul_eq_one h1)).2
      ⟨hiW d, eq_inv_of_mul_eq_one_right h1 ▸ hg⟩)
  obtain ⟨e, rfl⟩ : g ∣ x := Ideal.mem_span_singleton.1 (hS ▸ Ideal.subset_span hx)
  exact ⟨↑u⁻¹ * e, by simp [mul_assoc]⟩

/-- In a domain, a finite product of ideals each containing a nonzero element is nonzero. -/
private theorem Ideal.prod_span_insert_ne_bot {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι]
    (b : ι → A) (hb : ∀ j, b j ≠ 0) (a : ι → Set A) :
    ∏ j, Ideal.span (insert (b j) (a j)) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro j _ h0
  have hmem : b j ∈ Ideal.span (insert (b j) (a j)) := Ideal.subset_span (Set.mem_insert _ _)
  rw [h0] at hmem
  exact hb j hmem

end Algebra

namespace AlgebraicGeometry.Scheme

section FunctionField

variable (X : Scheme.{u}) [IsIntegral X]

/-- The points of an integral scheme at which a given rational function is regular form an open
subset. -/
theorem isOpen_setOf_mem_range_algebraMap_stalk (t : X.functionField) :
    IsOpen {x : X | t ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨c, rfl⟩
  obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq c
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  refine ⟨U, fun y hy ↦ ⟨X.presheaf.germ U y hy s, ?_⟩, U.isOpen, hxU⟩
  rw [algebraMap_germ_eq_germToFunctionField, algebraMap_germ_eq_germToFunctionField]

variable {X}

/-- The homomorphism from the coordinate ring `A` of an affine base `Spec A` to the function
field of an integral scheme `X` over it. -/
noncomputable def Hom.baseToFunctionField {A : Type u} [CommRing A] (f : X ⟶ Spec (.of A)) :
    A →+* X.functionField :=
  (X.germToFunctionField ⊤).hom.comp ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom

/-- Defining equation for the sealed definition `Scheme.Hom.baseToFunctionField`. -/
theorem Hom.baseToFunctionField_def {A : Type u} [CommRing A] (f : X ⟶ Spec (.of A)) :
    f.baseToFunctionField =
      (X.germToFunctionField ⊤).hom.comp ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom :=
  (rfl)

/-- The image in the function field of an element of the coordinate ring of the base is the germ
of its pullback to any nonempty open subset. -/
theorem Hom.baseToFunctionField_apply {A : Type u} [CommRing A] (f : X ⟶ Spec (.of A)) (r : A)
    (U : X.Opens) [Nonempty U] :
    f.baseToFunctionField r = X.germToFunctionField U
      (X.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of A)).inv r))) :=
  (X.presheaf.germ_res_apply (homOfLE le_top) _ _ _).symm

/-- The elements of the coordinate ring of the base are regular at every point. -/
theorem Hom.baseToFunctionField_mem_range {A : Type u} [CommRing A] (f : X ⟶ Spec (.of A))
    (r : A) (x : X) :
    f.baseToFunctionField r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  ⟨X.presheaf.germ ⊤ x trivial (f.appTop ((Scheme.ΓSpecIso (.of A)).inv r)),
    algebraMap_germ_eq_germToFunctionField X _ _⟩

/-- For a dominant morphism from an integral scheme to the spectrum of a domain `A`, the
homomorphism from `A` to the function field is injective. -/
theorem Hom.baseToFunctionField_injective {A : Type u} [CommRing A] [IsDomain A]
    (f : X ⟶ Spec (.of A)) [IsDominant f] : Function.Injective f.baseToFunctionField := by
  have h : f.baseToFunctionField = ((Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec (.of A)).germToFunctionField ⊤ ≫ f.functionFieldMap).hom := by
    rw [f.germToFunctionField_functionFieldMap ⊤]
    rfl
  rw [h]
  simp only [CommRingCat.hom_comp, RingHom.coe_comp]
  exact f.functionFieldMap.hom.injective.comp
    (((Spec (.of A)).germToFunctionField_injective ⊤).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).injective)

end FunctionField

section FractionLocus

variable (X : Scheme.{u}) [IsIntegral X]

/-- The *fraction locus* of a ring homomorphism `ψ : D →+* K(X)` into the function field of an
integral scheme `X` and of an element `h` of `D`: the set of the points `x` such that `ψ` takes
its values in the local ring `𝒪_{X,x}` and `ψ h` is a unit of `𝒪_{X,x}`. -/
def fractionLocus {D : Type*} [CommRing D] (ψ : D →+* X.functionField) (h : D) : Set X :=
  {x | (∀ d, ψ d ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
    ∃ u : (X.presheaf.stalk x)ˣ, algebraMap (X.presheaf.stalk x) X.functionField u = ψ h}

variable {X}

/-- Membership in the fraction locus. -/
theorem mem_fractionLocus_iff {D : Type*} [CommRing D] {ψ : D →+* X.functionField} {h : D}
    {x : X} : x ∈ X.fractionLocus ψ h ↔
      (∀ d, ψ d ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
        ∃ u : (X.presheaf.stalk x)ˣ, algebraMap (X.presheaf.stalk x) X.functionField u = ψ h :=
  Iff.rfl

/-- At a point of the fraction locus of `ψ` and `h`, the inverse of `ψ h` lies in the local
ring. -/
theorem inv_mem_range_of_mem_fractionLocus {D : Type*} [CommRing D] {ψ : D →+* X.functionField}
    {h : D} {x : X} (hx : x ∈ X.fractionLocus ψ h) :
    (ψ h)⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  obtain ⟨u, hu⟩ := hx.2
  refine ⟨↑u⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← hu, ← map_mul, Units.inv_mul, map_one]

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D] (f : X ⟶ Spec (.of A))
  (ψ : D →+* X.functionField) (h : D)

/-- **Fraction loci are open.** Let `X` be an integral scheme over `Spec A` and `D` a finitely
generated `A`-algebra with a homomorphism `ψ` of `A`-algebras to the function field of `X`. The
locus of the points `x` such that `ψ` takes its values in `𝒪_{X,x}` and `ψ h` is a unit of
`𝒪_{X,x}` is open. -/
theorem isOpen_fractionLocus [Algebra.FiniteType A D]
    (hψ : ψ.comp (algebraMap A D) = f.baseToFunctionField) : IsOpen (X.fractionLocus ψ h) := by
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A D).FG)
  -- the locus is cut out by finitely many conditions, on the generators of `D` and on `(ψ h)⁻¹`
  have key : X.fractionLocus ψ h =
      {_x | ψ h ≠ 0} ∩ ((⋂ t ∈ T,
        {x | ψ t ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range}) ∩
        {x | (ψ h)⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨?_, fun t _ ↦ hx.1 t, inv_mem_range_of_mem_fractionLocus hx⟩,
      fun ⟨h0, hT', hinv⟩ ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hx.2
      rw [← hu]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
    · have hall (d : D) : ψ d ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
        have hd : d ∈ Algebra.adjoin A (T : Set D) := hT ▸ Algebra.mem_top
        induction hd using Algebra.adjoin_induction with
        | mem t ht => exact hT' t ht
        | algebraMap r =>
          rw [← RingHom.comp_apply, hψ]
          exact f.baseToFunctionField_mem_range r x
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
      refine ⟨hall, ?_⟩
      obtain ⟨c, hc⟩ := hall h
      obtain ⟨c', hc'⟩ := hinv
      have hcc : c * c' = 1 := IsFractionRing.injective (X.presheaf.stalk x) X.functionField (by
        rw [map_mul, hc, hc', mul_inv_cancel₀ h0, map_one])
      exact ⟨Units.mkOfMulEqOne c c' hcc, hc⟩
  rw [key]
  refine (isOpen_const (p := ψ h ≠ 0)).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_biInter_finset fun t _ ↦ X.isOpen_setOf_mem_range_algebraMap_stalk (ψ t)
  · exact X.isOpen_setOf_mem_range_algebraMap_stalk _

/-- **Fraction loci map to the spectrum of the fraction algebra.** Let `X` be an integral scheme
over `Spec A` and `D` an `A`-algebra with a homomorphism `ψ` of `A`-algebras to the function
field of `X`. An open subset `U` of `X` at whose points `ψ` takes its values in the local ring
and `ψ h` is a unit of the local ring has a morphism to `Spec D[1/h]` over `Spec A`. -/
theorem exists_hom_Spec_away_of_subset_fractionLocus
    (hψ : ψ.comp (algebraMap A D) = f.baseToFunctionField) (U : X.Opens)
    (hU : (U : Set X) ⊆ X.fractionLocus ψ h) :
    ∃ g : U.toScheme ⟶ Spec (.of (Localization.Away h)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away h))) = U.ι ≫ f := by
  by_cases hne : Nonempty U
  · -- `ψ` factors through the sections over `U`, which embed into the function field
    have hinj := X.germToFunctionField_injective U
    let θ : D →+* Γ(X, U) := RingHom.codRestrictOfInjective ψ (X.germToFunctionField U).hom hinj
      fun d ↦ TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
        fun x hx ↦ (hU hx).1 d
    have hθ (d : D) : X.germToFunctionField U (θ d) = ψ d :=
      RingHom.codRestrictOfInjective_comp_apply _ _ hinj _ d
    -- the inverse of `ψ h` is a section over `U` as well, so `h` becomes a unit
    obtain ⟨s, hs⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
        (U := U) fun x hx ↦ inv_mem_range_of_mem_fractionLocus (hU hx)
    have hunit : IsUnit (θ h) := by
      refine IsUnit.of_mul_eq_one s (hinj ?_)
      obtain ⟨x⟩ := hne
      obtain ⟨u, hu⟩ := (hU x.property).2
      rw [map_mul, hθ, hs, map_one, mul_inv_cancel₀]
      rw [← hu]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
    let θ' : Localization.Away h →+* Γ(X, U) := IsLocalization.Away.lift h hunit
    refine ⟨U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom θ'), ?_⟩
    have hcomp : CommRingCat.ofHom (algebraMap A (Localization.Away h)) ≫ CommRingCat.ofHom θ' =
        (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
      ext r
      refine hinj ?_
      have h1 : θ' (algebraMap A (Localization.Away h) r) = θ (algebraMap A D r) := by
        rw [IsScalarTower.algebraMap_apply A D (Localization.Away h)]
        exact IsLocalization.Away.lift_eq h hunit _
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      rw [h1, hθ, ← RingHom.comp_apply, hψ, f.baseToFunctionField_apply r U]
    rw [Category.assoc, ← Spec.map_comp, hcomp, Spec.map_comp, Spec.map_comp, Category.assoc,
      Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · have : IsEmpty U.toScheme := not_nonempty_iff.mp hne
    exact ⟨(isInitialOfIsEmpty).to _, (isInitialOfIsEmpty).hom_ext _ _⟩

end FractionLocus

/-- The stalk ideal at `x` of the inverse image along `f : X ⟶ Spec A` of the ideal sheaf of an
ideal `J` of `A` is the extension of `J` along `A → 𝒪_{X,x}`. -/
theorem IdealSheafData.stalkIdeal_comap_ofIdealTop_map_ΓSpecIso_inv {X : Scheme.{u}}
    {A : Type u} [CommRing A] (J : Ideal A) (f : X ⟶ Spec (.of A)) (x : X) :
    ((IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap f).stalkIdeal x =
      J.map ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  rw [stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU, ideal_comap_ofIdealTop_map_ΓSpecIso_inv, Ideal.map_map]
  congr 1
  rw [← CommRingCat.hom_comp, Category.assoc]
  congr 2
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Category.assoc, TopCat.Presheaf.germ_res]
  rfl

/-- If the inverse image of the ideal sheaf of a finite product of ideals of `R` along a morphism
to `Spec R` is an effective Cartier divisor, then so is the inverse image of each factor. -/
theorem IdealSheafData.isEffectiveCartier_comap_ofIdealTop_of_prod {Y : Scheme.{u}}
    {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι) (I : ι → Ideal R)
    (f : Y ⟶ Spec (.of R))
    (h : ((IdealSheafData.ofIdealTop
      ((∏ i ∈ s, I i).map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap f).IsEffectiveCartier)
    {i : ι} (hi : i ∈ s) :
    ((IdealSheafData.ofIdealTop
      ((I i).map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap f).IsEffectiveCartier := by
  rw [← Ideal.mapHom_apply, map_prod, ofIdealTop_prod, comap_prod,
    TauCeti.isEffectiveCartier_prod_iff] at h
  exact h i hi

section Cover

variable {X : Scheme.{u}} [IsIntegral X] {A : Type u} {K : Type*} [CommRing A] [Field K]
  [Algebra A K] {ι : Type*} (f : X ⟶ Spec (.of A)) (φ : K →+* X.functionField) (b : ι → A)
  (a : ι → Set A) (D : ι → Subalgebra A K)

/-- **Fraction loci cover.** Let `X` be an integral scheme over `Spec A` whose function field
contains a field `K` over `A`, and let `D j = A[a/b j : a ∈ a j]` be subalgebras of `K` with
elements `h j`, such that every ideal `(b j, a j)` becomes an effective Cartier divisor on `X`.
If every valuation subring `V` of `K` containing `A` contains some `D j` with `h j` a unit of
`V`, then every point `x` of `X` has, for some `j`, the algebra `D j` contained in `𝒪_{X,x}` and
`h j` a unit of `𝒪_{X,x}`. -/
theorem exists_mem_fractionLocus_of_isEffectiveCartier
    (hφ : φ.comp (algebraMap A K) = f.baseToFunctionField)
    (hb : ∀ j, algebraMap A K (b j) ≠ 0)
    (hD : ∀ j, D j =
      Algebra.adjoin A ((fun r ↦ algebraMap A K r / algebraMap A K (b j)) '' a j))
    (hI : ∀ j, ((IdealSheafData.ofIdealTop ((Ideal.span (insert (b j) (a j))).map
      (Scheme.ΓSpecIso (.of A)).inv.hom)).comap f).IsEffectiveCartier)
    (h : ∀ j, D j)
    (hV : ∀ V : ValuationSubring K, Set.range (algebraMap A K) ⊆ V →
      ∃ j, (D j : Set K) ⊆ V ∧ V.valuation (h j : K) = 1) (x : X) :
    ∃ j, x ∈ X.fractionLocus (φ.comp (D j).val.toRingHom) (h j) := by
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  let α : A →+* X.presheaf.stalk x :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom
  have hα (r : A) : i (α r) = φ (algebraMap A K r) := by
    rw [← RingHom.comp_apply φ, hφ]
    exact algebraMap_germ_eq_germToFunctionField X _ _
  -- a valuation subring of the function field dominating the local ring at `x`
  obtain ⟨W, hW⟩ := (LocalSubring.range i).exists_le_valuationSubring
  obtain ⟨j, hjD, hjh⟩ := hV (W.comap φ) (by
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← hα]
    exact hW.1 ⟨α r, rfl⟩)
  -- the ideal `(b j, a j) 𝒪_{X,x}` is principal, hence generated by `b j`
  obtain ⟨g, -, hg⟩ := (hI j).exists_stalkIdeal_eq_span_singleton x
  rw [IdealSheafData.stalkIdeal_comap_ofIdealTop_map_ΓSpecIso_inv, Ideal.map_span] at hg
  have hib : i (α (b j)) ≠ 0 := by
    rw [hα]
    exact (map_ne_zero φ).2 (hb j)
  have hdiv : ∀ y ∈ α '' insert (b j) (a j), i y / i (α (b j)) ∈ W := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hα, hα, ← map_div₀]
    rcases hr with rfl | hr
    · rw [div_self (hb j), map_one]
      exact W.one_mem
    · exact hjD (hD j ▸ Algebra.subset_adjoin ⟨r, hr, rfl⟩)
  have hdvd (r : A) (hr : r ∈ a j) : α (b j) ∣ α r :=
    IsLocalRing.dvd_of_span_eq_span_singleton_of_div_mem hW hg ⟨b j, Set.mem_insert _ _, rfl⟩
      hib hdiv ⟨r, Set.mem_insert_of_mem _ hr, rfl⟩
  -- so the generators `a / b j` of `D j` lie in `𝒪_{X,x}`
  have hmem : ∀ t ∈ D j, φ t ∈ i.range := by
    intro t ht
    rw [hD j] at ht
    induction ht using Algebra.adjoin_induction with
    | mem t ht =>
      obtain ⟨r, hr, rfl⟩ := ht
      obtain ⟨c, hc⟩ := hdvd r hr
      refine ⟨c, ?_⟩
      rw [map_div₀, ← hα, ← hα, hc, map_mul, mul_div_cancel_left₀ _ hib]
    | algebraMap r => exact ⟨α r, hα r⟩
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  refine ⟨j, fun d ↦ hmem d d.property, ?_⟩
  -- and `h j`, a unit of `W` lying in `𝒪_{X,x}`, is a unit of `𝒪_{X,x}`
  obtain ⟨c, hc⟩ := hmem (h j) (h j).property
  have hcu : IsUnit c := IsLocalRing.isUnit_of_valuation_eq_one hW (by
    rw [hc]
    exact ValuationSubring.valuation_map_eq_one le_rfl hjh)
  exact ⟨hcu.unit, hc⟩

end Cover

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

open Scheme IdealSheafData

/-- The blowup of a scheme along an ideal sheaf whose support has empty interior is dominant. -/
theorem Scheme.IdealSheafData.isDominant_blowupToBase {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : interior (I.support : Set X) = ∅) : IsDominant I.blowupToBase :=
  have w := witness_blowupToBase hI
  have := w.isIso
  (isDominant_morphismRestrict_iff _ w.dense).mp inferInstance

/-- The blowup of an irreducible scheme along an ideal sheaf whose support is not everything is
dominant. -/
theorem Scheme.IdealSheafData.isDominant_blowupToBase_of_support_ne_top {X : Scheme.{u}}
    [IrreducibleSpace X] {I : X.IdealSheafData} (hI : I.support ≠ ⊤) :
    IsDominant I.blowupToBase := by
  refine isDominant_blowupToBase ?_
  -- in an irreducible space a nonempty open set is dense, and a dense closed set is everything
  refine Set.not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ ↦ hI (SetLike.coe_injective ?_)
  simpa using I.support.isClosed.dense_iff.1
    ((isOpen_interior.dense ⟨x, hx⟩).mono interior_subset)

variable {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

omit [Field K] [Algebra A K] [IsFractionRing A K] in
/-- On the spectrum of a domain, the ideal sheaf of a nonzero ideal is not supported
everywhere. -/
theorem Scheme.IdealSheafData.support_ofIdealTop_map_ΓSpecIso_inv_ne_top {I : Ideal A}
    (hI : I ≠ ⊥) : (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).support ≠ ⊤ := by
  -- the generic point `(0)` would lie in the support, so `(0)` would contain `I`
  intro h
  have hmem : (⊥ : PrimeSpectrum A) ∈
      ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).support : Set (Spec (.of A))) :=
    h ▸ trivial
  simp only [coe_support_ofIdealTop, Spec_zeroLocus] at hmem
  refine hI (eq_bot_iff.2 fun r hr ↦ ?_)
  simpa using (PrimeSpectrum.mem_zeroLocus _ _).1 hmem (Ideal.mem_map_of_mem _ hr)

namespace Scheme.Hom

variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A)) [IsDominant f]

variable (K) in
/-- The embedding of the fraction field `K` of a domain `A` into the function field of an
integral scheme `X` with a dominant morphism to `Spec A`. -/
noncomputable def fractionRingToFunctionField : K →+* X.functionField :=
  IsFractionRing.lift f.baseToFunctionField_injective

/-- The embedding of the fraction field of `A` into the function field of `X` extends the
homomorphism from `A`. -/
@[simp]
theorem fractionRingToFunctionField_algebraMap (r : A) :
    f.fractionRingToFunctionField K (algebraMap A K r) = f.baseToFunctionField r :=
  IsFractionRing.lift_algebraMap f.baseToFunctionField_injective r

/-- The embedding of the fraction field of `A` into the function field of `X` extends the
homomorphism from `A`. -/
theorem fractionRingToFunctionField_comp_algebraMap :
    (f.fractionRingToFunctionField K).comp (algebraMap A K) = f.baseToFunctionField := by
  ext r
  rw [RingHom.comp_apply]
  exact f.fractionRingToFunctionField_algebraMap (K := K) r

/-- The embedding of a subalgebra of the fraction field of `A` into the function field of `X`
is a homomorphism of `A`-algebras. -/
theorem fractionRingToFunctionField_comp_val_comp_algebraMap (D : Subalgebra A K) :
    ((f.fractionRingToFunctionField K).comp D.val.toRingHom).comp (algebraMap A D) =
      f.baseToFunctionField :=
  f.fractionRingToFunctionField_comp_algebraMap (K := K) ▸ rfl

/-- The *fraction locus* of a finitely generated subalgebra `D` of the fraction field of `A`
and of an element `h` of `D`, on an integral scheme `X` with a dominant morphism to `Spec A`:
the open subset of the points `x` such that `D ⊆ 𝒪_{X,x}` and `h` is a unit of `𝒪_{X,x}`. -/
noncomputable def fractionOpens (D : Subalgebra A K) [Algebra.FiniteType A D] (h : D) :
    X.Opens :=
  ⟨X.fractionLocus ((f.fractionRingToFunctionField K).comp D.val.toRingHom) h,
    isOpen_fractionLocus f _ h (f.fractionRingToFunctionField_comp_val_comp_algebraMap D)⟩

/-- The underlying set of the fraction locus. -/
@[simp]
theorem coe_fractionOpens (D : Subalgebra A K) [Algebra.FiniteType A D] (h : D) :
    (f.fractionOpens D h : Set X) =
      X.fractionLocus ((f.fractionRingToFunctionField K).comp D.val.toRingHom) h :=
  (rfl)

/-- **Fraction loci map to the spectra of the fraction algebras.** The locus of the points `x`
of `X` such that `D ⊆ 𝒪_{X,x}` and `h` is a unit of `𝒪_{X,x}` has a morphism to `Spec D[1/h]`
over `Spec A`. -/
theorem exists_hom_fractionOpens_Spec_away (D : Subalgebra A K) [Algebra.FiniteType A D]
    (h : D) :
    ∃ g : (f.fractionOpens D h).toScheme ⟶ Spec (.of (Localization.Away h)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away h))) =
        (f.fractionOpens D h).ι ≫ f :=
  exists_hom_Spec_away_of_subset_fractionLocus f _ h
    (f.fractionRingToFunctionField_comp_val_comp_algebraMap D) _ subset_rfl

/-- **Fraction loci cover a scheme where the ideals of fractions are invertible.** Let `A` be a
domain with fraction field `K`, and `X` an integral scheme with a dominant morphism to `Spec A`.
Let `D j = A[a/b j : a ∈ a j]` be finitely generated subalgebras of `K` with elements `h j`, such
that every ideal `(b j, a j)` becomes an effective Cartier divisor on `X`. If every valuation
subring `V` of `K` containing `A` contains some `D j` with `h j` a unit of `V`, then the
fraction loci of the `D j` and `h j` cover `X`. -/
theorem iSup_fractionOpens_eq_top_of_isEffectiveCartier {ι : Type*} (b : ι → A)
    (hb : ∀ j, b j ≠ 0) (a : ι → Set A) (D : ι → Subalgebra A K)
    [∀ j, Algebra.FiniteType A (D j)]
    (hD : ∀ j, D j =
      Algebra.adjoin A ((fun r ↦ algebraMap A K r / algebraMap A K (b j)) '' a j))
    (hI : ∀ j, ((ofIdealTop ((Ideal.span (insert (b j) (a j))).map
      (Scheme.ΓSpecIso (.of A)).inv.hom)).comap f).IsEffectiveCartier)
    (h : ∀ j, D j)
    (hV : ∀ V : ValuationSubring K, Set.range (algebraMap A K) ⊆ V →
      ∃ j, (D j : Set K) ⊆ V ∧ V.valuation (h j : K) = 1) :
    ⨆ j, f.fractionOpens (D j) (h j) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨j, hj⟩ := exists_mem_fractionLocus_of_isEffectiveCartier f
    (f.fractionRingToFunctionField K) b a D f.fractionRingToFunctionField_comp_algebraMap
    (fun j ↦ (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (hb j)) hD hI h hV x
  exact Opens.mem_iSup.2 ⟨j, hj⟩

end Scheme.Hom

/-- **One blowup dominates finitely many fraction algebras.** Let `A` be a domain with fraction
field `K`, and let `D j = A[a/b j : a ∈ a j]` be finitely many finitely generated subalgebras of
`K`, with `b j ≠ 0`, each with an element `h j`. If every valuation subring `V` of `K` containing
`A` contains some `D j` with `h j` a unit of `V`, then the blowup of `Spec A` along the ideal
`∏ j, (b j, a j)` is covered by open subschemes `U j` with morphisms `U j ⟶ Spec (D j)[1/h j]`
over `Spec A`. The proof takes for `U j` the locus of the points `y` of the blowup such that
`D j ⊆ 𝒪_{Y,y}` and `h j` is a unit of `𝒪_{Y,y}`. -/
theorem exists_iSup_opens_blowup_eq_top_and_hom_Spec_away {ι : Type*} [Fintype ι] (b : ι → A)
    (hb : ∀ j, b j ≠ 0) (a : ι → Finset A) (D : ι → Subalgebra A K)
    (hD : ∀ j, D j =
      Algebra.adjoin A ((fun r ↦ algebraMap A K r / algebraMap A K (b j)) '' (a j : Set A)))
    (h : ∀ j, D j)
    (hV : ∀ V : ValuationSubring K, Set.range (algebraMap A K) ⊆ V →
      ∃ j, (D j : Set K) ⊆ V ∧ V.valuation (h j : K) = 1) :
    ∃ U : ι → (ofIdealTop ((∏ j, Ideal.span (insert (b j) (a j : Set A))).map
        (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup.Opens,
      ⨆ j, U j = ⊤ ∧ ∀ j, ∃ g : (U j).toScheme ⟶ Spec (.of (Localization.Away (h j))),
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))) =
          (U j).ι ≫ (ofIdealTop ((∏ j, Ideal.span (insert (b j) (a j : Set A))).map
            (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase := by
  have hsupp := support_ofIdealTop_map_ΓSpecIso_inv_ne_top
    (Ideal.prod_span_insert_ne_bot b hb fun j ↦ (a j : Set A))
  have := isIntegral_blowup hsupp
  have := isDominant_blowupToBase_of_support_ne_top hsupp
  have (j : ι) : Algebra.FiniteType A (D j) := by
    rw [← Subalgebra.fg_iff_finiteType, hD j]
    classical
    exact ⟨(a j).image _, by rw [Finset.coe_image]⟩
  refine ⟨fun j ↦ Scheme.Hom.fractionOpens _ (D j) (h j),
    Scheme.Hom.iSup_fractionOpens_eq_top_of_isEffectiveCartier _ b hb (fun j ↦ (a j : Set A)) D
      hD (fun j ↦ ?_) h hV,
    fun j ↦ Scheme.Hom.exists_hom_fractionOpens_Spec_away _ (D j) (h j)⟩
  -- the product ideal becomes invertible on its blowup, hence so does each factor
  exact isEffectiveCartier_comap_ofIdealTop_of_prod Finset.univ
    (fun j ↦ Ideal.span (insert (b j) (a j : Set A))) _
    (isEffectiveCartier_comap_blowupToBase _) (Finset.mem_univ j)

/-- **One blowup dominates finitely many finitely generated subalgebras of the fraction field.**
Let `A` be a domain with fraction field `K`, and let `D j` be finitely many finitely generated
`A`-subalgebras of `K`, each with an element `h j`. If every valuation subring `V` of `K`
containing `A` contains some `D j` with `h j` a unit of `V`, then there is a nonzero finitely
generated ideal `I` of `A` whose blowup is covered by open subschemes `U j` with morphisms
`U j ⟶ Spec (D j)[1/h j]` over `Spec A`. The ideal is `∏ j, (b j, a j)` for a presentation
`D j = A[a/b j : a ∈ a j]` of the generators of `D j` over a common denominator. -/
theorem exists_ideal_iSup_opens_blowup_eq_top_and_hom_Spec_away {ι : Type*} [Finite ι]
    (D : ι → Subalgebra A K) (hD : ∀ j, (D j).FG) (h : ∀ j, D j)
    (hV : ∀ V : ValuationSubring K, Set.range (algebraMap A K) ⊆ V →
      ∃ j, (D j : Set K) ⊆ V ∧ V.valuation (h j : K) = 1) :
    ∃ I : Ideal A, I ≠ ⊥ ∧ I.FG ∧
      ∃ U : ι → (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup.Opens,
        ⨆ j, U j = ⊤ ∧ ∀ j, ∃ g : (U j).toScheme ⟶ Spec (.of (Localization.Away (h j))),
          g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))) =
            (U j).ι ≫ (ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase := by
  classical
  cases nonempty_fintype ι
  choose T hT using hD
  -- clear the denominators of the generators of each `D j`
  have key (j : ι) : ∃ (b : A) (r : K → A), b ≠ 0 ∧
      ∀ t ∈ T j, algebraMap A K (r t) = algebraMap A K b * t := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) (T j)
    choose! r hr using hb
    exact ⟨b, r, nonZeroDivisors.coe_ne_zero b, fun t ht ↦ by rw [hr t ht, Algebra.smul_def]⟩
  choose b r hb hr using key
  have hb' (j : ι) : algebraMap A K (b j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (hb j)
  have hD' (j : ι) : D j = Algebra.adjoin A
      ((fun x ↦ algebraMap A K x / algebraMap A K (b j)) '' ((T j).image (r j) : Set A)) := by
    rw [← hT j]
    congr 1
    ext t
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    refine ⟨fun ht ↦ ⟨t, ht, ?_⟩, ?_⟩
    · rw [hr j t ht, mul_div_cancel_left₀ _ (hb' j)]
    · rintro ⟨t', ht', rfl⟩
      rwa [hr j t' ht', mul_div_cancel_left₀ _ (hb' j)]
  refine ⟨∏ j, Ideal.span (insert (b j) ((T j).image (r j) : Set A)),
    Ideal.prod_span_insert_ne_bot b hb _, ?_,
    exists_iSup_opens_blowup_eq_top_and_hom_Spec_away b hb (fun j ↦ (T j).image (r j)) D hD' h hV⟩
  refine Finset.prod_induction _ Ideal.FG (fun _ _ ↦ Ideal.FG.mul) ?_ fun j _ ↦ ?_
  · exact ⟨{1}, by simp⟩
  · exact Submodule.fg_span ((Finset.finite_toSet _).insert _)

end AlgebraicGeometry
