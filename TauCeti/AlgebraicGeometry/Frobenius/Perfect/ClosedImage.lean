/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.VCover
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Functors on perfect rings represented by a closed image

Let `Φ : F ⟶ Hom(Spec -, Z)` be an injective map from a functor `F` on perfect rings in which
`p = 0` to the functor of points of a scheme `Z`. Suppose that points of `F` can be glued along
finite v-covers and that `F` is covered, at the points over perfect fields, by finitely many schemes
`Y i` whose maps to `Z` are universally closed, for instance proper. Then `F` is the functor of
points of the reduced closed subscheme `X` of `Z` whose points are the images of the `Y i`
(`TauCeti.exists_iso_perfectPoints_of_universallyClosed`). In other words, `F` is represented by
the perfection of `X`.

Bhatt and Scholze use an argument of this kind to show that the Schubert varieties in the Witt
vector affine Grassmannian are perfections of projective schemes: here `F` is the functor of
lattices of bounded type, the `Y i` are Demazure resolutions, and `Φ` is given by sections of a line
bundle.

The point is the surjectivity. A point `Spec A ⟶ X` need not lift to some `Y i`, but it does so over
the members of a finite v-cover `A ⟶ B k`. The resulting points of `F` over the `B k` agree over all
rings which receive two of them, because `Φ` is injective, so they are glued to a point over `A`.

## Main result

* `TauCeti.exists_iso_perfectPoints_of_universallyClosed`: the representability of `F`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {F : PerfAlg.{u} p ⥤ Type u} {Z : Scheme.{u}}
  {Φ : F ⟶ perfectPoints p Z} {ι : Type*} {Y : ι → Scheme.{u}} {g : ∀ i, Y i ⟶ Z}
  {η : ∀ i, perfectPoints p (Y i) ⟶ F}

/-- If every point of `F` over a perfect field comes from some `Y i`, then the images of the points
of `F` in `Z` are contained in the union of the images of the `Y i`. -/
private theorem range_app_subset (hη : ∀ i, η i ≫ Φ = perfectPointsMap p (g i))
    (hF : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
      ∃ (i : ι) (x : Spec K.obj ⟶ Y i), (η i).app K x = y) {A : PerfAlg.{u} p} {y : F.obj A}
    {z : Spec A.obj ⟶ Z} (hz : Φ.app A y = z) : Set.range z ⊆ ⋃ i, Set.range (g i) := by
  rintro _ ⟨(𝔭 : PrimeSpectrum A.obj), rfl⟩
  -- The point `𝔭` of `Spec A` is the image of a perfect field `K`.
  obtain ⟨K, _, _, _, φ, hφ⟩ :=
    𝔭.asIdeal.exists_ringHom_perfectField_ker_eq A.natCast_eq_zero
  let K' : PerfAlg.{u} p := ⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩
  let f : A ⟶ K' := ObjectProperty.homMk (CommRingCat.ofHom φ)
  obtain ⟨i, x, hx⟩ := hF K' (Field.toIsField K) (F.map f y)
  let w : Spec K'.obj := (⊥ : PrimeSpectrum K)
  have hw : Spec.map f.hom w = 𝔭 := PrimeSpectrum.ext hφ
  have h : x ≫ g i = Spec.map f.hom ≫ z := by
    rw [← hz]
    exact congr(($(hη i)).app K' x).symm.trans
      ((congrArg (Φ.app K') hx).trans (Φ.naturality_apply f y))
  refine Set.mem_iUnion.mpr ⟨i, x w, ?_⟩
  rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]

/-- A point of `Z` over a perfect ring which is contained in the union of the images of the `Y i`
comes from points of `F` over the members of a finite v-cover. -/
private theorem exists_isVCover_app_eq [Finite ι] [∀ i, UniversallyClosed (g i)]
    (hη : ∀ i, η i ≫ Φ = perfectPointsMap p (g i)) {A : PerfAlg.{u} p} (z : Spec A.obj ⟶ Z)
    (hz : Set.range z ⊆ ⋃ i, Set.range (g i)) :
    ∃ (κ : Type) (_ : Finite κ) (B : κ → PerfAlg.{u} p) (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ y : F.obj (B k), Φ.app (B k) y = Spec.map (f k).hom ≫ z := by
  -- The base changes of the `Y i` to `Spec A` form a v-surjective family, so that `z` lifts to the
  -- `Y i` over a finite v-cover.
  have hg : IsVSurjective fun i ↦ Limits.pullback.snd (g i) z :=
    .of_universallyClosed fun a ↦ by
      obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp (hz ⟨a, rfl⟩)
      obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x a hx
      exact ⟨i, w, hw⟩
  obtain ⟨κ, _, B, f, hf, h⟩ := hg.exists_isVCover_comp_eq (𝟙 (Spec A.obj))
  refine ⟨κ, ‹_›, B, f, hf, fun k ↦ ?_⟩
  obtain ⟨i, w, hw⟩ := h k
  refine ⟨(η i).app (B k) (w ≫ Limits.pullback.fst _ _),
    congr(($(hη i)).app (B k) (w ≫ Limits.pullback.fst _ _)).trans ?_⟩
  have := congr($hw ≫ z)
  rw [Category.comp_id, Category.assoc, ← Limits.pullback.condition, ← Category.assoc] at this
  exact this

omit [Fact p.Prime] in
/-- A point `x` of `F` over a perfect ring `A` is mapped to the point `z` of `Z` if this holds over
the members of a finite v-cover of `A`. -/
private theorem app_eq_of_isVCover {κ : Type} [Finite κ] {A : PerfAlg.{u} p}
    {B : κ → PerfAlg.{u} p} {f : ∀ k, A ⟶ B k} (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    {x : F.obj A} {z : Spec A.obj ⟶ Z}
    (h : ∀ k, Φ.app (B k) (F.map (f k) x) = Spec.map (f k).hom ≫ z) : Φ.app A x = z :=
  ext_of_forall_mem_range
    ((isVSurjective_specMap_iff_isVCover_pi fun k ↦ (f k).hom).mpr hf).exists_mem_range
      fun k ↦ (Φ.naturality_apply (f k) x).symm.trans (h k)

/-- **Representability by a closed image.** Let `Φ : F ⟶ Hom(Spec -, Z)` be an injective map from a
functor on perfect rings in which `p = 0` to the functor of points of a scheme `Z`, such that
compatible points of `F` over the members of a finite v-covering family come from a point of `F`.
Let `Y i` be finitely many schemes with maps `η i` from their functors of points to `F`, which cover
the points of `F` over perfect fields, and suppose that the composites with `Φ` are given by
universally closed morphisms `g i : Y i ⟶ Z`. Then `Φ` is an isomorphism from `F` to the functor of
points of the reduced closed subscheme of `Z` whose set of points is the union of the images of the
`g i`. -/
theorem exists_iso_perfectPoints_of_universallyClosed [Finite ι] [∀ i, UniversallyClosed (g i)]
    (hΦ : ∀ A, Function.Injective (Φ.app A))
    (hF : ∀ ⦃κ : Type⦄ [Finite κ] ⦃A : PerfAlg.{u} p⦄ ⦃B : κ → PerfAlg.{u} p⦄ (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover → ∀ y : ∀ k, F.obj (B k),
        (∀ k l (C : PerfAlg.{u} p) (a : B k ⟶ C) (b : B l ⟶ C), f k ≫ a = f l ≫ b →
          F.map a (y k) = F.map b (y l)) → ∃ x, ∀ k, F.map (f k) x = y k)
    (hη : ∀ i, η i ≫ Φ = perfectPointsMap p (g i))
    (hK : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
      ∃ (i : ι) (x : Spec K.obj ⟶ Y i), (η i).app K x = y) :
    ∃ (X : Scheme.{u}) (j : X ⟶ Z) (e : F ≅ perfectPoints p X),
      IsReduced X ∧ IsClosedImmersion j ∧ Set.range j = ⋃ i, Set.range (g i) ∧
        e.hom ≫ perfectPointsMap p j = Φ := by
  let W : TopologicalSpace.Closeds Z :=
    ⟨⋃ i, Set.range (g i), isClosed_iUnion_of_finite fun i ↦ (g i).isClosedMap.isClosed_range⟩
  let I := Scheme.IdealSheafData.vanishingIdeal W
  -- A morphism from the reduced scheme `Spec A` to `Z` with image in `W` factors through `X`.
  have hI {A : PerfAlg.{u} p} (z : Spec A.obj ⟶ Z) :=
    Scheme.IdealSheafData.existsUnique_comp_subschemeι_vanishingIdeal_iff z W
  choose l hl using fun (A : PerfAlg.{u} p) (y : F.obj A) ↦
    ((hI _).mpr (range_app_subset hη hK (y := y) rfl)).exists
  let Ψ : F ⟶ perfectPoints p I.subscheme :=
    { app A := ↾(l A)
      naturality A B f := by
        ext y
        refine (cancel_mono I.subschemeι).mp ((hl B _).trans ((Φ.naturality_apply f y).trans ?_))
        exact congr(Spec.map f.hom ≫ $(hl A y)).symm }
  have hΨ (A : PerfAlg.{u} p) : Function.Bijective (Ψ.app A) := by
    refine ⟨fun y y' h ↦ hΦ A ((hl A y).symm.trans (congr($h ≫ I.subschemeι).trans (hl A y'))),
      fun z ↦ ?_⟩
    -- The point `z` comes from points `y k` of `F` over a finite v-cover, which are compatible
    -- because `Φ` is injective.
    obtain ⟨κ, _, B, f, hf, h⟩ := exists_isVCover_app_eq hη (z ≫ I.subschemeι)
      ((hI _).mp ⟨z, rfl, fun _ ↦ (cancel_mono _).mp⟩)
    choose y hy using h
    obtain ⟨x, hx⟩ := hF f hf y fun k l C a b hab ↦ hΦ C <| by
      refine (Φ.naturality_apply a (y k)).trans (Eq.trans ?_ (Φ.naturality_apply b (y l)).symm)
      rw [hy, hy]
      exact ((perfectPoints p Z).map_comp_apply _ _ _).symm.trans
        (congr((perfectPoints p Z).map $hab _).trans ((perfectPoints p Z).map_comp_apply _ _ _))
    exact ⟨x, (cancel_mono I.subschemeι).mp ((hl A x).trans
      (app_eq_of_isVCover hf fun k ↦ (congrArg _ (hx k)).trans (hy k)))⟩
  have : IsIso Ψ := (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr (hΨ A)
  exact ⟨I.subscheme, I.subschemeι, asIso Ψ, inferInstance, inferInstance,
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal W),
    by ext A y; exact hl A y⟩

end TauCeti
