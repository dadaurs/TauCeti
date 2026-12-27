/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.RingTheory.Prismatic.Nygaard
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Transport of an ideal filtration under a right t-exact triangulated functor

The finite extensions in the proof of Bhatt–Scholze, Proposition 12.8 (3),
only require discreteness of the transported grades. Right t-exactness
provides surjectivity on degree-zero cohomology. No flatness of the ring
map or exactness on all modules is required.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory DerivedCategory.TStructure

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))

/-- Apply the derived functor to a module placed in degree zero. -/
abbrev transport := singleFunctor (ModuleCat.{u} A) 0 ⋙ F

/-- Degree-zero cohomology of the derived transport. -/
abbrev transportH0 := transport F ⋙ homologyFunctor (ModuleCat.{u} B) 0

variable [F.CommShift ℤ] [F.IsTriangulated]

private theorem isGE_subquotient {K L : Ideal A} (h : L ≤ K)
    (hgr : ((transport F).obj (.of A (K ⧸ Submodule.comap K.subtype L))).IsGE 0)
    (hQ : ((transport F).obj (.of A (A ⧸ K))).IsGE 0) :
    ((transport F).obj (.of A (A ⧸ L))).IsGE 0 := by
  let f := (Submodule.comap K.subtype L).mapQ L K.subtype le_rfl
  have hex : Function.Exact f (Submodule.factor h) := by
    rw [LinearMap.exact_iff, Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id,
      Submodule.range_mapQ, Submodule.range_subtype]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
  have hs := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f (Submodule.factor h) hex.linearMap_comp_eq_zero)
    hex hinj (Submodule.factor_surjective h)
  exact t.isGE₂ _ (F.map_distinguished _ hs.singleTriangle_distinguished) 0 hgr hQ

variable (M : ℕ → Ideal A) (hzero : M 0 = ⊤) (hanti : Antitone M)
  (hgr : ∀ i, ((transport F).obj (.of A (M i ⧸ Submodule.comap (M i).subtype (M (i + 1))))).IsGE 0)

include hzero hanti hgr in
/-- Discreteness from below for every finite quotient, by successive extensions. -/
theorem isGE_transport_quotient (n : ℕ) :
    ((transport F).obj (.of A (A ⧸ M n))).IsGE 0 := by
  induction n with
  | zero =>
    rw [hzero]
    apply t.isGE_of_isZero
    apply (transport F).map_isZero
    exact ModuleCat.isZero_of_subsingleton _
  | succ n ih => exact isGE_subquotient F (hanti (Nat.le_succ n)) (hgr n) ih

variable [F.RightTExact t t]

/-- Right t-exactness rules out positive cohomology on all modules. -/
theorem isLE_transport (N : ModuleCat.{u} A) : ((transport F).obj N).IsLE 0 :=
  F.isLE_obj t t ((singleFunctor _ 0).obj N) 0

/-- For a discrete transported quotient the fibre embeds as a submodule of
the transported middle term, and the quotient map is surjective on H⁰. -/
theorem shortExact_transportH0 {S : ShortComplex (ModuleCat.{u} A)} (hs : S.ShortExact)
    (hQ : ((transport F).obj S.X₃).IsGE 0) :
    (S.map (transportH0 F)).ShortExact := by
  have h := F.map_distinguished _ hs.singleTriangle_distinguished
  exact ShortComplex.ShortExact.mk' (HomologySequence.exact₂ _ h 0)
    (Pretriangulated.Triangle.mono_homologyFunctor_map_mor₁_of_isGE _ h hQ le_rfl)
    (Pretriangulated.Triangle.epi_homologyFunctor_map_mor₂_of_isLE _ h (isLE_transport F _) le_rfl)

omit [F.RightTExact t t] in
include hzero hanti hgr in
/-- When the unit and the transported grades are discrete, so are the steps. -/
theorem isGE_transport_step (hu : ((transport F).obj (.of A A)).IsGE 0) (n : ℕ) :
    ((transport F).obj (.of A (M n))).IsGE 0 := by
  have hQ := isGE_transport_quotient F M hzero hanti hgr n
  have h := F.map_distinguished _ (M n).shortExact_quotientShortComplex.singleTriangle_distinguished
  refine (isGE_iff _ _).2 fun i hi ↦
    (HomologySequence.exact₁ _ h (i - 1) i).isZero_of_both_zeros ?_ ?_
  · exact (isZero_of_isGE ((transport F).obj (.of A (A ⧸ M n))) 0 (i - 1) (by lia)).eq_of_src _ _
  · exact (isZero_of_isGE ((transport F).obj (.of A A)) 0 i hi).eq_of_tgt _ _

include hzero hanti hgr in
/-- The transported inclusion and projection form a short exact sequence. -/
theorem shortExact_transportH0_step (n : ℕ) :
    ((M n).quotientShortComplex.map (transportH0 F)).ShortExact :=
  shortExact_transportH0 F (M n).shortExact_quotientShortComplex
    (isGE_transport_quotient F M hzero hanti hgr n)

variable (e : (transportH0 F).obj (.of A A) ≅ ModuleCat.of B B)

/-- Map of a transported ideal to the target ring using the unit identification. -/
abbrev transportInclusion (K : Ideal A) : (transportH0 F).obj (.of A K) →ₗ[B] B :=
  ((transportH0 F).map (ModuleCat.ofHom K.subtype) ≫ e.hom).hom

/-- The ideal cut out by the image of the transported inclusion. -/
@[expose] def transportIdeal (K : Ideal A) : Ideal B :=
  LinearMap.range (transportInclusion F e K)

include hzero hanti hgr in
/-- The map to the ring identifies degree-zero cohomology with its image ideal. -/
@[expose] def transportIdealEquiv (n : ℕ) :
    (transportH0 F).obj (.of A (M n)) ≃ₗ[B] transportIdeal F e (M n) :=
  LinearEquiv.ofInjective (transportInclusion F e (M n))
    (e.toLinearEquiv.injective.comp
      (shortExact_transportH0_step F M hzero hanti hgr n).moduleCat_injective_f)

include hzero hanti hgr in
/-- The entire derived fibre is the image ideal placed in degree zero. -/
def transportIdealIso (hu : ((transport F).obj (.of A A)).IsGE 0) (n : ℕ) :
    (transport F).obj (.of A (M n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (transportIdeal F e (M n))) :=
  have := isGE_transport_step F M hzero hanti hgr hu n
  have := isLE_transport F (.of A (M n))
  isoSingleFunctorHomology _ 0 ≪≫
    (singleFunctor _ 0).mapIso (transportIdealEquiv F M hzero hanti hgr e n).toModuleIso

omit [F.RightTExact t t] in
/-- The quotient of two transported discrete terms remains discrete from below
when the induced map on degree-zero cohomology is injective. -/
theorem isGE_transport_of_mono {S : ShortComplex (ModuleCat.{u} A)} (hs : S.ShortExact)
    (h₁ : ((transport F).obj S.X₁).IsGE 0) (h₂ : ((transport F).obj S.X₂).IsGE 0)
    (hm : Mono ((transportH0 F).map S.f)) : ((transport F).obj S.X₃).IsGE 0 := by
  have h := F.map_distinguished _ hs.singleTriangle_distinguished
  refine (isGE_iff _ _).2 fun i hi ↦
    (HomologySequence.exact₃ _ h i (i + 1)).isZero_of_both_zeros
      ((isZero_of_isGE ((transport F).obj S.X₂) 0 i hi).eq_of_src _ _) ?_
  by_cases he : i + 1 = 0
  · exact (HomologySequence.mono_homologyMap_mor₁_iff _ h i (i + 1)).mp (by rw [he]; exact hm)
  · exact (isZero_of_isGE ((transport F).obj S.X₁) 0 (i + 1) (by lia)).eq_of_tgt _ _

include hzero hanti hgr in
/-- The identification with the image ideal induces the original inclusion
after projection to the ring on H⁰. -/
theorem transportIdealIso_inclusion (hu : ((transport F).obj (.of A A)).IsGE 0) (n : ℕ) :
    have := isLE_transport F (.of A (M n))
    homAddEquivOfIsLE (Y := (transport F).obj (.of A (M n))) (q := 0)
      (ModuleCat.of B B)
      ((transportIdealIso F M hzero hanti hgr e hu n).hom ≫
        (singleFunctor _ 0).map (ModuleCat.ofHom (transportIdeal F e (M n)).subtype)) =
      (transportH0 F).map (ModuleCat.ofHom (M n).subtype) ≫ e.hom := by
  have := isGE_transport_step F M hzero hanti hgr hu n
  have := isLE_transport F (.of A (M n))
  dsimp only
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply]
  unfold transportIdealIso
  simp only [Iso.trans_hom, Functor.mapIso_hom,
    homologyFunctor_map_isoSingleFunctorHomology_hom_comp]
  ext x
  rfl

end TauCeti.Prismatic.Nygaard
