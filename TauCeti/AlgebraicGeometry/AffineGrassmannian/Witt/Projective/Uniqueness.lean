/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.Schubert
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.PullbackEquivalence

/-!
# Uniqueness of the ample line bundle on a Witt vector Schubert variety

Let `p` be a prime and `μ : Fin n → ℕ`, and let `Y` be a perfect scheme which represents the Witt
vector Schubert variety `Gr_{≤μ}`, for instance the perfection of the projective scheme of
`TauCeti.AffineGrassmannian.exists_isProjectiveOver_schubertWittLatticeSubfunctor`. This theorem
gives an ample line bundle `L` on `Y` whose pullback to the Demazure resolution `ψ : D_μ → Gr_{≤μ}`
is the determinant line: there are isomorphisms `φ` of the values of `L` at the images of the points
of `D_μ` with the determinant lines of the filtrations, compatible with base change. This file
shows that the pair `(L, φ)` is unique up to unique isomorphism, because the pullback of line
bundles along `ψ` is fully faithful.

## Main definitions

* `TauCeti.AffineGrassmannian.IsDemazureDetLineEquiv`: the compatibility of the isomorphisms `φ`
  with base change.

## Main results

* `TauCeti.AffineGrassmannian.existsUnique_iso_of_isDemazureDetLineEquiv`: the uniqueness.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Proposition 6.1, Theorem 8.3, Remark 8.5 and Theorem 8.8.
-/

open AlgebraicGeometry CategoryTheory TensorProduct TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

/-- The pullbacks of two modules `N` and `M` along `η : F ⟶ G` are isomorphic if their values at the
image points of `η` are identified with the same modules `T A x`, such that elements of the values
of `N` and of `M` which correspond to each other have corresponding images under the transition
maps. -/
private theorem exists_pullback_iso_of_semilinearEquiv {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u}
    (η : F ⟶ G) {N M : PointModule G} {R : PerfAlg.{u} p → Type*} [∀ A, Semiring (R A)]
    {σ : ∀ A : PerfAlg.{u} p, A.obj →+* R A} {σ' : ∀ A : PerfAlg.{u} p, R A →+* A.obj}
    [∀ A, RingHomInvPair (σ A) (σ' A)] [∀ A, RingHomInvPair (σ' A) (σ A)]
    {T : ∀ A : PerfAlg.{u} p, F.obj A → Type*} [∀ A x, AddCommMonoid (T A x)]
    [∀ A x, Module (R A) (T A x)] (φ : ∀ A x, N.value (η.app A x) ≃ₛₗ[σ A] T A x)
    (φ' : ∀ A x, M.value (η.app A x) ≃ₛₗ[σ A] T A x)
    (h : ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (x : F.obj A) h a b, φ A x a = φ' A x b →
      φ B (F.map f x) (N.restrict f h a) = φ' B (F.map f x) (M.restrict f h b)) :
    ∃ i : (PointModule.pullback η).obj N ≅ (PointModule.pullback η).obj M,
      ∀ (A : PerfAlg.{u} p) (x : F.obj A) (a : N.value (η.app A x)),
        φ' A x (PointModule.appAt i.hom x a) = φ A x a := by
  let l (A : PerfAlg.{u} p) (x : F.obj A) : ((PointModule.pullback η).obj N).value x ≃ₗ[A.obj]
      ((PointModule.pullback η).obj M).value x := (φ A x).trans (φ' A x).symm
  have hl (A : PerfAlg.{u} p) (x : F.obj A) (a) : φ' A x (l A x a) = φ A x a :=
    (φ' A x).apply_symm_apply _
  refine ⟨PointModule.isoMk l fun A B f x y hy a ↦ ?_,
    fun A x a ↦ (congrArg (φ' A x) (PointModule.appAt_isoMk_hom l _ x a)).trans (hl A x a)⟩
  subst hy
  refine (φ' B _).injective ((hl B _ _).trans ?_)
  exact (congrArg _ (PointModule.restrict_pullback η N f rfl a)).trans <|
    (h f x _ a _ (hl A x a).symm).trans
      (congrArg _ (PointModule.restrict_pullback η M f rfl _)).symm

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ}

/-- Let `e` be a map from `Gr_{≤μ}` to a functor `G`, for instance the functor of points of a
perfect scheme which represents `Gr_{≤μ}`, and let `M` be a module on `G`. Let `φ` be isomorphisms
of the values of `M` at the images of the points `x` of the Demazure resolution `D_μ` with the
determinant lines of the filtrations given by `x`. This says that `φ` carries the transition maps of
`M` along maps `f : A ⟶ B` of perfect rings to the base change maps of the determinant lines. Then
`φ` identifies the pullback of `M` to `D_μ` with the determinant line. The isomorphisms of
`TauCeti.AffineGrassmannian.exists_isProjectiveOver_schubertWittLatticeSubfunctor` have this
property. -/
public abbrev IsDemazureDetLineEquiv {G : PerfAlg.{u} p ⥤ Type u}
    (e : perfectSchubertFunctor p n μ ⟶ G) (M : PointModule G)
    (φ : ∀ (A : PerfAlg.{u} p) (x : WittDemazureLattice μ A),
      M.value (e.app A ((wittDemazureResolutionToSchubert p n μ).app _ x)) ≃ₛₗ[A.toQuotientSpan]
        x.filtration.detLine) : Prop :=
  ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (x : WittDemazureLattice μ A) h s,
    letI := (Ideal.quotientMap (Ideal.span {(p : WittVector p B.obj)})
      (WittVector.map f.hom.hom) Ideal.span_natCast_le_comap).toAlgebra
    φ B ((wittDemazureResolution p n μ).map
        ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).map f) x)
        (M.restrict f h s) =
      x.detLineAwayNatCastBaseChangeEquiv (WittVector.map f.hom.hom)
        (ProjectiveLattice.awayNatCastBaseChange_standard _) rfl (1 ⊗ₜ φ A x s)

/-- Modules on `G` with compatible identifications of the values at the images of the points of
`D_μ` with the determinant lines have isomorphic pullbacks to `D_μ`. -/
private theorem exists_pullback_iso_of_isDemazureDetLineEquiv {G : PerfAlg.{u} p ⥤ Type u}
    {e : perfectSchubertFunctor p n μ ⟶ G} {N M : PointModule G} {φ φ'}
    (hφ : IsDemazureDetLineEquiv e N φ) (hφ' : IsDemazureDetLineEquiv e M φ') :
    ∃ i : (PointModule.pullback (perfectDemazureResolutionToSchubert p μ ≫ e)).obj N ≅
        (PointModule.pullback (perfectDemazureResolutionToSchubert p μ ≫ e)).obj M,
      ∀ (A : PerfAlg.{u} p) (x : WittDemazureLattice μ A) s,
        φ' A x (PointModule.appAt i.hom x s) = φ A x s :=
  exists_pullback_iso_of_semilinearEquiv (perfectDemazureResolutionToSchubert p μ ≫ e) φ φ'
    fun f x h a b hab ↦ (hφ f x h a).trans <| .trans (by rw [hab]) (hφ' f x h b).symm

/-- **The ample line bundle on a Witt vector Schubert variety is unique up to unique isomorphism**
(Remark 8.5 and Theorem 8.8 of Bhatt and Scholze). Let `e` be an isomorphism of `Gr_{≤μ}` with the
functor of points of a perfect scheme `Y`. Let `L` and `M` be line bundles on `Y` whose pullbacks to
the Demazure resolution `D_μ` are identified with the determinant line, by `φ` and `φ'`. Then there
is a unique isomorphism `χ : L ≅ M` which carries `φ` to `φ'`. The line bundle and the
identification of `TauCeti.AffineGrassmannian.exists_isProjectiveOver_schubertWittLatticeSubfunctor`
satisfy the hypothesis on `(L, φ)`. -/
public theorem existsUnique_iso_of_isDemazureDetLineEquiv {Y : Scheme.{u}} [Y.IsPerfect p]
    (e : perfectSchubertFunctor p n μ ≅ perfectPoints p Y)
    {L M : InvertibleSheaf Y} {φ φ'}
    (hφ : IsDemazureDetLineEquiv e.hom ((pointModuleFunctor p Y).obj L.obj) φ)
    (hφ' : IsDemazureDetLineEquiv e.hom ((pointModuleFunctor p Y).obj M.obj) φ') :
    ∃! χ : L ≅ M, ∀ (A : PerfAlg.{u} p) (x : WittDemazureLattice μ A)
      (s : ((pointModuleFunctor p Y).obj L.obj).value
        (e.hom.app A ((wittDemazureResolutionToSchubert p n μ).app _ x))),
      φ' A x (PointModule.appAt ((pointModuleFunctor p Y).map χ.hom.hom) _ s) = φ A x s := by
  let K : InvertibleSheaf Y ⥤ PointModule _ :=
    ObjectProperty.ι _ ⋙ pointModuleFunctor p Y ⋙
      PointModule.pullback (perfectDemazureResolutionToSchubert p μ ≫ e.hom)
  obtain ⟨hK⟩ : Nonempty K.FullyFaithful := by
    refine (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr fun L M ↦ ?_
    have h (L : InvertibleSheaf Y) := (isVectorBundle_pointModuleFunctor (p := p)
      ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)
        L.rank_toFiniteLocallyFree_apply).pullback e.hom
    have (A : PerfAlg.{u} p) := (h L).finite (A := A)
    have (A : PerfAlg.{u} p) := (h L).projective (A := A)
    have (A : PerfAlg.{u} p) := (h M).projective (A := A)
    refine (PointModule.bijective_pullback_map_of_comp_eq (Category.id_comp _)
      (bijective_pullback_perfectDemazureResolutionToSchubert_map (h L).isCartesian
        (h M).isCartesian)).comp ?_
    exact ((ObjectProperty.fullyFaithfulι _).comp
      (pointModuleFunctorFullyFaithful p Y)).map_bijective L M
  -- The isomorphism of the pullbacks to `D_μ` given by `φ` and `φ'` comes from a unique
  -- isomorphism of line bundles.
  obtain ⟨i, hi⟩ := exists_pullback_iso_of_isDemazureDetLineEquiv hφ hφ'
  have hi' (A : PerfAlg.{u} p) (x : WittDemazureLattice μ A) (s) :
      φ' A x (PointModule.appAt (K.map (hK.preimage i.hom)) x s) = φ A x s :=
    (congrArg (φ' A x) congr(PointModule.appAt $(hK.map_preimage i.hom) x s)).trans (hi A x s)
  exact ⟨hK.preimageIso i, hi', fun χ hχ ↦ Iso.ext <| hK.map_injective <|
    PointModule.hom_ext fun A x s ↦ (φ' A x).injective <| (hχ A x s).trans (hi' A x s).symm⟩

end TauCeti.AffineGrassmannian
