/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.ClosedImage
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Scheme.Characteristic

/-!
# Functors represented by perfections of projective schemes with an ample line bundle

Let `F` be a functor on perfect rings in which `p = 0` and `D` a line bundle on `F`
(`TauCeti.PointModule.IsVectorBundle`). This file has a criterion for `F` to be represented by the
perfection of a projective scheme on which `D` is ample
(`TauCeti.PointModule.IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints`): it is enough that
some power `D^{⊗ m}` with `m > 0` is the pullback of an ample line bundle under an injective map `Φ`
from `F` to the functor of points of a proper scheme `Z` over `𝔽_p`, that points of `F` can be
glued along finite v-covers, and that finitely many proper (or only universally closed) schemes over
`𝔽_p` cover the points of `F` over perfect fields.

The scheme is the reduced closed subscheme `X` of `Z` whose set of points is the union of the images
of the perfections of the schemes which cover `F`
(`TauCeti.exists_iso_perfectPoints_of_universallyClosed`). The line bundle `D` on the functor of
points of `X^perf` comes from a line bundle on `X^perf`. It is ample because its `m`-th power is the
pullback of an ample line bundle on `Z` along the affine morphism `X^perf ⟶ X ⟶ Z`.

Bhatt and Scholze use this argument for the Schubert varieties in the Witt vector affine
Grassmannian, where `D` is the determinant line and `Z` a projective space.

## Main results

* `TauCeti.PointModule.IsVectorBundle.exists_isAmple_pullback_iso`: a line bundle on the functor of
  points of a perfect scheme comes from an ample line bundle if a positive power is the pullback of
  an ample line bundle along an affine morphism.
* `TauCeti.PointModule.IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints`: the criterion.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.PointModule

variable {p : ℕ} [Fact p.Prime] {F : PerfAlg.{u} p ⥤ Type u} {Z : Scheme.{u}}
  {Φ : F ⟶ perfectPoints p Z} {D : PointModule F} {m : ℕ} {O : InvertibleSheaf Z}

/-- **A criterion for a line bundle on the points of a perfect scheme to be ample.** Let `F` be
represented by a perfect scheme `X`, let `j : X ⟶ Z` be an affine morphism and `D` a line bundle on
`F`. If a positive power of `D` corresponds to the pullback along `j` of an ample line bundle on
`Z`, then `D` corresponds to an ample line bundle on `X`. -/
theorem IsVectorBundle.exists_isAmple_pullback_iso {X : Scheme.{u}} [X.IsPerfect p]
    (hD : D.IsVectorBundle 1) (hm : 0 < m) (e : F ≅ perfectPoints p X) {j : X ⟶ Z} [IsAffineHom j]
    (hO : (LineBundleClass.mk O).IsAmple)
    (α : (PointModule.pullback (e.hom ≫ perfectPointsMap p j)).obj
      ((pointModuleFunctor p Z).obj O.obj) ≅ TauCeti.tensorPow D m) :
    ∃ L : InvertibleSheaf X, (LineBundleClass.mk L).IsAmple ∧
      Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p X).obj L.obj) ≅ D) := by
  obtain ⟨E, hE, ⟨β⟩⟩ := exists_pointModuleFunctor_iso _ (hD.pullback e.inv)
  let L : InvertibleSheaf X :=
    ⟨E.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr hE⟩
  let β' : (pointModuleFunctor p X).obj L.obj ≅ (PointModule.pullback e.inv).obj D := β
  -- Pulling back along an isomorphism of functors and its inverse gives the same module. The last
  -- isomorphism identifies `M` with its pullback along the identity, which has the same values and
  -- transition maps.
  let γ {G H : PerfAlg.{u} p ⥤ Type u} (i : G ≅ H) (M : PointModule G) :
      (PointModule.pullback i.hom).obj ((PointModule.pullback i.inv).obj M) ≅ M :=
    ((pullbackComp i.hom i.inv).app M).symm ≪≫
      eqToIso (congrArg (fun η ↦ (PointModule.pullback η).obj M) i.hom_inv_id) ≪≫ Iso.refl _
  refine ⟨L, .of_pow hm ?_, ⟨(PointModule.pullback e.hom).mapIso β' ≪≫ γ e D⟩⟩
  -- The `m`-th power of `L` is the pullback of `O`, since both have the same module of points.
  let δ : (pointModuleFunctor p X).obj (L.objTensorPow m).obj ≅
      (pointModuleFunctor p X).obj ((InvertibleSheaf.pullback j).obj O).obj :=
    pointModuleTensorPowIso p L.obj m ≪≫ tensorPowMapIso β' m ≪≫
      (pullbackTensorPowIso e.inv D m).symm ≪≫ (PointModule.pullback e.inv).mapIso α.symm ≪≫
        (PointModule.pullback e.inv).mapIso ((pullbackComp e.hom (perfectPointsMap p j)).app _) ≪≫
          γ e.symm _ ≪≫ (pointModuleFunctorPullbackIso p j).app O.obj
  have h : LineBundleClass.mk L ^ m = LineBundleClass.pullback j (LineBundleClass.mk O) := by
    rw [← LineBundleClass.mk_objTensorPow, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨(pointModuleFunctorFullyFaithful p X).preimageIso δ⟩
  exact h ▸ hO.pullback j

/-- **A criterion for a functor to be the perfection of a projective scheme.** Let `F` be a functor
on perfect rings in which `p = 0`, such that compatible points over the members of a finite
v-covering family come from a point of `F`, and let `D` be a line bundle on `F`. Let `Z` be a proper
scheme over `𝔽_p` and `Φ` an injective map from `F` to the functor of points of `Z`, such that some
positive power of `D` is the pullback of an ample line bundle on `Z`. Let finitely many schemes
`Y i`, universally closed over `𝔽_p`, for instance proper schemes, cover the points of `F` over
perfect fields. Then `F` is represented by the perfection of a projective scheme
`X` over `𝔽_p`, and `D` corresponds to an ample line bundle on `X^perf`. -/
theorem IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints
    [Z.Over (Spec (.of (Fp.{u} p)))] [IsProper (Z ↘ Spec (.of (Fp.{u} p)))]
    (hD : D.IsVectorBundle 1) (hm : 0 < m) (hO : (LineBundleClass.mk O).IsAmple)
    (α : (PointModule.pullback Φ).obj ((pointModuleFunctor p Z).obj O.obj) ≅ TauCeti.tensorPow D m)
    (hΦ : ∀ A, Function.Injective (Φ.app A))
    (hF : ∀ ⦃κ : Type⦄ [Finite κ] ⦃A : PerfAlg.{u} p⦄ ⦃B : κ → PerfAlg.{u} p⦄ (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover → ∀ y : ∀ k, F.obj (B k),
        (∀ k l (C : PerfAlg.{u} p) (a : B k ⟶ C) (b : B l ⟶ C), f k ≫ a = f l ≫ b →
          F.map a (y k) = F.map b (y l)) → ∃ x, ∀ k, F.map (f k) x = y k)
    {ι : Type*} [Finite ι] {Y : ι → Scheme.{u}}
    (c : ∀ i, Y i ⟶ Spec (.of (Fp.{u} p))) [∀ i, UniversallyClosed (c i)]
    {η : ∀ i, perfectPoints p (Y i) ⟶ F}
    (hη : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
      ∃ (i : ι) (x : Spec K.obj ⟶ Y i), (η i).app K x = y) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : F ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)), (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅ D) := by
  have hY (i : ι) : (p : Γ(Y i, ⊤)) = 0 :=
    SchemeCharP.iff_natCast_eq_zero.mp (SchemeCharP.iff_structureMap.mpr ⟨c i⟩)
  let r (i : ι) := (Y i).fromPerfection p (hY i)
  -- The maps from the perfections of the `Y i` to `Z` are given by morphisms, which lie over `𝔽_p`.
  choose g hg using fun i ↦
    bijective_perfectPointsMap.surjective (perfectPointsMap p (r i) ≫ η i ≫ Φ)
  have hgc (i : ι) : g i ≫ Z ↘ Spec (.of (Fp.{u} p)) = r i ≫ c i := Subsingleton.elim _ _
  have (i : ι) : UniversallyClosed (g i) :=
    have : UniversallyClosed (g i ≫ Z ↘ Spec (.of (Fp.{u} p))) := hgc i ▸ inferInstance
    .of_comp_of_isSeparated (g i) (Z ↘ Spec (.of (Fp.{u} p)))
  -- A scheme and its perfection have the same points over perfect rings.
  have hη' (K : PerfAlg.{u} p) (hK : IsField K.obj) (y : F.obj K) :
      ∃ (i : ι) (x : _), (perfectPointsMap p (r i) ≫ η i).app K x = y := by
    obtain ⟨i, x, hx⟩ := hη K hK y
    obtain ⟨x', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
      ((perfectPointsMap p (r i)).app K)).mp inferInstance).surjective x
    exact ⟨i, x', hx⟩
  obtain ⟨X, j, e, -, _, -, rfl⟩ := exists_iso_perfectPoints_of_universallyClosed hΦ hF
    (fun i ↦ (Category.assoc _ _ _).trans (hg i).symm) hη'
  let : X.Over (Spec (.of (Fp.{u} p))) := ⟨j ≫ Z ↘ _⟩
  have : IsProper (X ↘ Spec (.of (Fp.{u} p))) := inferInstanceAs (IsProper (j ≫ Z ↘ _))
  have hX : (p : Γ(X, ⊤)) = 0 :=
    SchemeCharP.iff_natCast_eq_zero.mp (SchemeCharP.iff_structureMap.mpr ⟨X ↘ _⟩)
  let q := X.fromPerfection p hX
  let e' : F ≅ perfectPoints p (X.perfection p hX) := e ≪≫ (asIso (perfectPointsMap p q)).symm
  have he' : e'.hom ≫ perfectPointsMap p (q ≫ j) = e.hom ≫ perfectPointsMap p j := by
    rw [perfectPointsMap_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc, asIso_inv,
      IsIso.inv_hom_id_assoc]
  exact ⟨X, inferInstance, .of_isAmple (Fp.{u} p) (hO.pullback j), hX, e',
    hD.exists_isAmple_pullback_iso hm e' (j := q ≫ j) hO (eqToIso (by rw [he']) ≪≫ α)⟩

end TauCeti.PointModule
