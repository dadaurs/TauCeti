/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Perfection.AugmentedBaseLocus

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.LineBundle
import TauCeti.RingTheory.Perfect.PointModule.Transport

/-!
# Extension of sections from closed subfunctors

Let `X` be a proper scheme over `𝔽_p` and `Y = X^perf`. The positivity theorem for line bundles in
characteristic `p` extends sections of positive powers of a line bundle `L` from `B^perf` to `Y`, if
`B` is a closed subscheme of `X` that contains the augmented base locus of `L`, and the restriction
of `L` to `B^perf` is semiample. This file states it for modules on functors of perfect rings, in
the form in which it is used for functors that are not yet known to be schemes.

Let `ψ` be a map from the functor of points of `Y` to a functor `G`, let `D` be a module on `G`, and
suppose that `L` represents `ψ^* D`. Let `G'` be a functor over `G` such that the restriction of `D`
to `G'` is the pullback of a semiample line bundle along a map from `G'` to the functor of points of
a scheme `Y'`. For instance, `G'` can be the functor of points of `Y'`, with an ample line bundle.
Suppose that `ψ` maps `B^perf` to `G'`. Then the restriction of `L` to `B^perf` is a pullback of a
semiample line bundle, hence semiample. So every section over `G'` of a positive power of `D` agrees
on `B^perf` with a section over `Y` (`TauCeti.exists_section_pullback_eval_eq`).

The closed subscheme `B` can be constructed from its points over perfect fields by
`TauCeti.exists_isClosedImmersion_iff_of_forall_exists_section`.

## Main results

* `TauCeti.surjective_pullbackSection_of_surjective_pullbackSections`: if the sections of a sheaf
  extend along a morphism of perfect schemes, then so do the sections of its module of points.
* `TauCeti.exists_section_pullback_eval_eq`: extension of sections of positive powers from a closed
  subfunctor.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.6 and proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- Let `g : B ⟶ Y` be a morphism of perfect schemes such that the sections of `g^* E` over `B` are
pullbacks of sections of `E` over `Y`, and let `M` be a module on the functor of points of `Y` which
is isomorphic to the module of points of `E`. Then every section of the pullback of `M` along `g` is
the pullback of a section of `M`. -/
theorem surjective_pullbackSection_of_surjective_pullbackSections {B Y : Scheme.{u}}
    [B.IsPerfect p] [Y.IsPerfect p] {g : B ⟶ Y} {E : Y.Modules}
    (hg : Function.Surjective (g.pullbackSections E ⊤)) {M : PointModule (perfectPoints p Y)}
    (φ : (pointModuleFunctor p Y).obj E ≅ M) :
    Function.Surjective (PointModule.pullbackSection (perfectPointsMap p g) (M := M)) := by
  intro u
  let P := (pointModuleFunctorPullbackIso p g).app E
  -- The section of `g^* E` given by `u`, and an extension of it to `Y`.
  let u' := PointModule.mapSection P.hom (PointModule.mapSection
    ((PointModule.pullback (perfectPointsMap p g)).map φ.inv) u)
  obtain ⟨r, hr⟩ := hg (Scheme.Modules.pointModuleSectionsEquiv (p := p) _ u')
  refine ⟨PointModule.mapSection φ.hom ((E.pointModuleSectionsEquiv (p := p)).symm r),
    PointModule.sections_ext fun A y ↦ ?_⟩
  let a := PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm r) (y ≫ g)
  have ha : PointModule.appAt P.hom y a = PointModule.appAt P.hom y
      (PointModule.appAt φ.inv (y ≫ g) (PointModule.eval u y)) := by
    refine (g.appAt_pointModuleFunctorPullbackIso_hom_eval E y r).trans ?_
    rw [hr, Equiv.symm_apply_apply]
    exact (PointModule.eval_mapSection _ _ y).trans
      (congrArg _ (PointModule.eval_mapSection _ _ y))
  refine (PointModule.eval_pullbackSection (perfectPointsMap p g) _ y).trans
    ((PointModule.eval_mapSection φ.hom _ _).trans
      ((congrArg _ ((PointModule.bijective_appAt_hom P y).injective ha)).trans ?_))
  exact congr(PointModule.appAt $(φ.inv_hom_id) (y ≫ g) (PointModule.eval u y))

variable {G G' : PerfAlg.{u} p ⥤ Type u} {ι : G' ⟶ G} {D : PointModule G}
  {R : Type u} [CommRing R] [IsNoetherianRing R] {B X Y' : Scheme.{u}}

/-- **Extension of sections from a closed subfunctor.** Let `X` be proper over a Noetherian ring,
with `p = 0` on `X`, let `i : B ⟶ X` be a closed immersion, and let `L` be a line bundle on `X^perf`
whose augmented base locus lies over `B`. Suppose that `L` represents the pullback of a module `D`
along a map `ψ` from the functor of points of `X^perf` to `G`, that `ψ` maps the points of `B^perf`
to `G'`, by a map `σ`, and that the restriction of `D` to `G'` is the pullback of a semiample line
bundle `L'` on a scheme `Y'`, for instance an ample one, along a map `e` from `G'` to the functor of
points of `Y'`. Then every section over `G'` of a positive power of `D` agrees on `B^perf` with a
section over `X^perf`. -/
theorem exists_section_pullback_eval_eq (f : X ⟶ Spec (.of R)) [IsProper f]
    {hX : (p : Γ(X, ⊤)) = 0} (hB : (p : Γ(B, ⊤)) = 0) {i : B ⟶ X} [IsClosedImmersion i]
    {L : InvertibleSheaf (X.perfection p hX)}
    (hl : (LineBundleClass.mk L).augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i)
    {ψ : perfectPoints p (X.perfection p hX) ⟶ G}
    (hL : Nonempty ((pointModuleFunctor p _).obj L.obj ≅ (PointModule.pullback ψ).obj D))
    (e : G' ⟶ perfectPoints p Y') {L' : InvertibleSheaf Y'}
    (hL' : (LineBundleClass.mk L').IsSemiample)
    (h : Nonempty ((PointModule.pullback e).obj ((pointModuleFunctor p Y').obj L'.obj) ≅
      (PointModule.pullback ι).obj D))
    {σ : perfectPoints p (B.perfection p hB) ⟶ G'}
    (hσ : σ ≫ ι = perfectPointsMap p (i.perfection p hB hX) ≫ ψ) {m : ℕ} (hm : 0 < m)
    (t : ((PointModule.pullback ι).obj (tensorPow D m)).sections) :
    ∃ s : ((PointModule.pullback ψ).obj (tensorPow D m)).sections,
      ∀ (A : PerfAlg.{u} p) (y : Spec A.obj ⟶ B.perfection p hB)
        (hy : G.map (𝟙 A) (ψ.app A (y ≫ i.perfection p hB hX)) = ι.app A (σ.app A y)),
        (tensorPow D m : PointModule G).restrict (𝟙 A) hy
          (PointModule.eval s (y ≫ i.perfection p hB hX)) = PointModule.eval t (σ.app A y) := by
  let g := i.perfection p hB hX
  -- The restriction of `L` to `B^perf` is the pullback of `L'`, so it is semiample.
  obtain ⟨β, hβ⟩ := (bijective_perfectPointsMap (p := p)).surjective (σ ≫ e)
  have hgL : (LineBundleClass.pullback g (LineBundleClass.mk L)).IsSemiample := by
    have h₁ := PointModule.nonempty_pullback_comp_iso σ h
    rw [← hβ, hσ] at h₁
    replace h₁ := h₁.map fun a ↦ (pointModuleFunctorPullbackIso p β).symm.app L'.obj ≪≫ a
    have h₂ : LineBundleClass.pullback β (LineBundleClass.mk L') =
        LineBundleClass.pullback g (LineBundleClass.mk L) := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
      exact nonempty_pointModuleFunctor_iso_iff.mp
        (h₁.map2 (fun a b ↦ a ≪≫ b.symm) (nonempty_pointModuleFunctor_pullback_iso hL g))
    exact h₂ ▸ hL'.pullback β
  have hs := ((LineBundleClass.isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset
    f hB hl).mp hgL).surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset f hB hl hm
      (LineBundleClass.mk_objTensorPow L m)
  have := L.isQuasicoherent_obj
  obtain ⟨φ⟩ := nonempty_pointModuleFunctor_tensorPow_iso hL m
  exact PointModule.exists_section_eval_eq_of_surjective hσ
    (surjective_pullbackSection_of_surjective_pullbackSections hs φ) t

end TauCeti
