/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points

import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Points
import TauCeti.RingTheory.Perfect.Basic

/-!
# Isomorphisms and closed immersions of perfect schemes on points

A perfect scheme `Y` in characteristic `p` is determined by its functor of points
`TauCeti.perfectPoints p Y` on perfect rings in which `p = 0`, and so are the properties of a
morphism `f : Y ⟶ Z` of perfect schemes. This file has two instances of this. The morphism `f` is an
isomorphism exactly when it is one on points (`TauCeti.isIso_perfectPointsMap_iff`). It is a closed
immersion if it is injective on points and, for every point `z : Spec A ⟶ Z`, the condition on maps
`g : A ⟶ B` that `z` lifts to `Y` over `B` is of the form `g I = 0` for an ideal `I` of `A`
(`TauCeti.isClosedImmersion_of_perfectPoints`).

So a map `η : F ⟶ G` of functors on perfect rings which are represented by perfect schemes comes
from a closed immersion if it satisfies this condition
(`TauCeti.exists_isClosedImmersion_of_perfectPoints_iso`). For the inclusions of the bounded parts
of the Witt vector affine Grassmannian, which are defined by closed conditions on lattices, this
gives the closed immersions of Bhatt and Scholze.

## Main results

* `TauCeti.isIso_perfectPointsMap_iff`: isomorphisms of perfect schemes are detected on points.
* `TauCeti.isClosedImmersion_of_perfectPoints`: a criterion for closed immersions of perfect
  schemes.
* `TauCeti.exists_isClosedImmersion_of_perfectPoints_iso`: the same for maps of represented
  functors.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Y Z : Scheme.{u}}

variable (p) in
/-- **Isomorphisms of perfect schemes are detected on points**: a morphism of perfect schemes is an
isomorphism exactly when it is one on the functors of points on perfect rings. -/
theorem isIso_perfectPointsMap_iff [Y.IsPerfect p] [Z.IsPerfect p] {f : Y ⟶ Z} :
    IsIso (perfectPointsMap p f) ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun h ↦ inferInstance⟩
  obtain ⟨g, hg⟩ := (bijective_perfectPointsMap (p := p)).surjective (inv (perfectPointsMap p f))
  refine ⟨g, (bijective_perfectPointsMap (p := p)).injective ?_,
    (bijective_perfectPointsMap (p := p)).injective ?_⟩
  · rw [perfectPointsMap_comp, hg, IsIso.hom_inv_id]
    ext
    simp
  · rw [perfectPointsMap_comp, hg, IsIso.inv_hom_id]
    ext
    simp

/-- The case of `TauCeti.isClosedImmersion_of_perfectPoints` in which the target is the spectrum of
a perfect ring `A`. It is enough to consider the points of the target given by maps from `A`. -/
private theorem isClosedImmersion_of_perfectPoints_Spec [Y.IsPerfect p] {A : PerfAlg.{u} p}
    (f : Y ⟶ Spec A.obj)
    (hf : ∀ (B : PerfAlg.{u} p) (y y' : Spec B.obj ⟶ Y), y ≫ f = y' ≫ f → y = y')
    {I : Ideal A.obj} (hI : ∀ {B : PerfAlg.{u} p} (g : A ⟶ B),
      (∃ y : Spec B.obj ⟶ Y, y ≫ f = Spec.map g.hom) ↔ I ≤ RingHom.ker g.hom.hom) :
    IsClosedImmersion f := by
  -- The closed subscheme is the spectrum of the perfect ring `C = A ⧸ √I`.
  let C : PerfAlg.{u} p := ⟨.of (A.obj ⧸ I.radical), isPerfectFpAlgebra_iff.mpr
    ⟨I.radical_isRadical.perfectRing_quotient_of_natCast_eq_zero A.natCast_eq_zero, by
      rw [← map_natCast (Ideal.Quotient.mk I.radical), A.natCast_eq_zero, map_zero]⟩⟩
  let q : A ⟶ C := ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.mk I.radical))
  have hq : IsClosedImmersion (Spec.map q.hom) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨s, hs⟩ := (hI q).mpr fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (I.le_radical ha)
  -- The lift `s : Spec C ⟶ Y` is an isomorphism, as it is one on points.
  have : IsIso s := by
    have : (Spec C.obj).IsPerfect p := C.isPerfect_Spec
    refine (isIso_perfectPointsMap_iff p).mp <| (NatTrans.isIso_iff_isIso_app _).mpr fun B ↦
      (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
    · intro (x : Spec B.obj ⟶ Spec C.obj) (x' : Spec B.obj ⟶ Spec C.obj) (h : x ≫ s = x' ≫ s)
      rw [← cancel_mono (Spec.map q.hom), ← hs, reassoc_of% h]
    · intro (y : Spec B.obj ⟶ Y)
      let g : A ⟶ B := ObjectProperty.homMk (Spec.preimage (y ≫ f))
      have hg : y ≫ f = Spec.map g.hom := (Spec.map_preimage _).symm
      have hle : I.radical ≤ RingHom.ker g.hom.hom := fun a ⟨k, hk⟩ ↦
        eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans ((hI g).mp ⟨y, hg⟩ hk))
      refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I.radical g.hom.hom hle)),
        hf B _ _ ((Category.assoc _ _ _).trans ?_)⟩
      rw [hs, hg, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk _ _ hle))
  rw [(IsIso.eq_inv_comp s).mpr hs]
  infer_instance

/-- **Closed immersions of perfect schemes on points.** A morphism `f : Y ⟶ Z` of perfect schemes is
a closed immersion if it is injective on points over perfect rings and if, for every point
`z : Spec A ⟶ Z` over a perfect ring, there is an ideal `I` of `A` such that a map `g : A ⟶ B` of
perfect rings kills `I` exactly when the restriction of `z` to `Spec B` lifts to `Y`. -/
theorem isClosedImmersion_of_perfectPoints [Y.IsPerfect p] [Z.IsPerfect p] (f : Y ⟶ Z)
    (hf : ∀ (A : PerfAlg.{u} p) (y y' : Spec A.obj ⟶ Y), y ≫ f = y' ≫ f → y = y')
    (hI : ∀ (A : PerfAlg.{u} p) (z : Spec A.obj ⟶ Z), ∃ I : Ideal A.obj,
      ∀ {B : PerfAlg.{u} p} (g : A ⟶ B),
        (∃ y : Spec B.obj ⟶ Y, y ≫ f = Spec.map g.hom ≫ z) ↔ I ≤ RingHom.ker g.hom.hom) :
    IsClosedImmersion f := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) Z.affineCover fun i ↦ ?_
  let z : Spec (Z.affineOpenCover.X i) ⟶ Z := Z.affineCover.f i
  have : IsOpenImmersion z := inferInstanceAs (IsOpenImmersion (Z.affineCover.f i))
  have hA : (Spec (Z.affineOpenCover.X i)).IsPerfect p := Scheme.IsPerfect.of_etale z
  let A : PerfAlg.{u} p := ⟨Z.affineOpenCover.X i, isPerfectFpAlgebra_iff.mpr
    ((Scheme.isPerfect_Spec_iff _).mp hA).symm⟩
  obtain ⟨I, hI⟩ := hI A z
  -- A point of the fibre product is a point of `Y` whose image in `Z` comes from `Spec A`.
  refine isClosedImmersion_of_perfectPoints_Spec (A := A) (I := I) (pullback.snd f z)
    (fun B y y' h ↦ pullback.hom_ext (hf B _ _ ?_) h) fun {B} g ↦
      Iff.trans ⟨fun ⟨y, hy⟩ ↦ ⟨y ≫ pullback.fst f z, ?_⟩, fun ⟨y, hy⟩ ↦
        ⟨pullback.lift y (Spec.map g.hom) hy, pullback.lift_snd _ _ _⟩⟩ (hI g)
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h]
  · rw [Category.assoc, pullback.condition, reassoc_of% hy]

/-- **Closed immersions of representing perfect schemes.** Let `η : F ⟶ G` be a map of functors on
perfect rings which are represented by perfect schemes `Y` and `Z`. If `η` is injective, and for
every `y ∈ G(A)` there is an ideal `I` of `A` such that a map `g : A ⟶ B` kills `I` exactly when the
image of `y` in `G(B)` comes from `F(B)`, then `η` is given by a closed immersion `Y ⟶ Z`. -/
theorem exists_isClosedImmersion_of_perfectPoints_iso [Y.IsPerfect p] [Z.IsPerfect p]
    {F G : PerfAlg.{u} p ⥤ Type u} (e : F ≅ perfectPoints p Y) (e' : G ≅ perfectPoints p Z)
    (η : F ⟶ G) (hη : ∀ A, Function.Injective (η.app A))
    (hI : ∀ (A : PerfAlg.{u} p) (y : G.obj A), ∃ I : Ideal A.obj, ∀ {B : PerfAlg.{u} p}
      (g : A ⟶ B), G.map g y ∈ Set.range (η.app B) ↔ I ≤ RingHom.ker g.hom.hom) :
    ∃ i : Y ⟶ Z, IsClosedImmersion i ∧ η ≫ e'.hom = e.hom ≫ perfectPointsMap p i := by
  obtain ⟨i, hi⟩ := (bijective_perfectPointsMap (p := p)).surjective (e.inv ≫ η ≫ e'.hom)
  have hi : η ≫ e'.hom = e.hom ≫ perfectPointsMap p i := by rw [hi, Iso.hom_inv_id_assoc]
  have key {A : PerfAlg.{u} p} (x : F.obj A) :
      (e.hom.app A x : Spec A.obj ⟶ Y) ≫ i = e'.hom.app A (η.app A x) := congr($(hi).app A x).symm
  have he (A) : Function.Surjective (e.hom.app A) := (e.app A).toEquiv.surjective
  have he' (A) : Function.Bijective (e'.hom.app A) := (e'.app A).toEquiv.bijective
  refine ⟨i, isClosedImmersion_of_perfectPoints (p := p) i (fun A y y' h ↦ ?_) fun A z ↦ ?_, hi⟩
  · obtain ⟨x, rfl⟩ := he A y
    obtain ⟨x', rfl⟩ := he A y'
    rw [key, key] at h
    rw [hη A ((he' A).injective h)]
  · obtain ⟨x, rfl⟩ := (he' A).surjective z
    obtain ⟨I, hI⟩ := hI A x
    refine ⟨I, fun {B} g ↦ Iff.trans ?_ (hI g)⟩
    have hg : Spec.map g.hom ≫ (e'.hom.app A x : Spec A.obj ⟶ Z) = e'.hom.app B (G.map g x) :=
      (e'.hom.naturality_apply g x).symm
    rw [hg]
    exact (he B).exists.trans <| exists_congr fun y ↦ by rw [key, (he' B).injective.eq_iff]

end TauCeti
