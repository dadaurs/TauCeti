/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Comparison
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Gluing
import TauCeti.AlgebraicGeometry.Descent.Perfection.PullbackSection
import TauCeti.RingTheory.Perfect.PointModule.InternalHom
import TauCeti.RingTheory.Perfect.PointModule.PullbackEquivalence

/-!
# Pullback of vector bundles to the Demazure resolution is fully faithful

Let `p` be a prime and `μ : Fin n → ℕ`, and let `ψ : D_μ → Gr_{≤μ}` be the Demazure resolution of
the Witt vector Schubert variety, on perfect rings with `p = 0`. This file shows that the pullback
along `ψ` is a fully faithful functor from vector bundles on `Gr_{≤μ}` to vector bundles on `D_μ`.
So a vector bundle on `Gr_{≤μ}` is determined by its pullback to `D_μ`, up to unique isomorphism.

As in the paper, the statement is reduced to sections by passing to the module of homomorphisms
(`TauCeti.PointModule.IsCartesian.bijective_pullback_map`). Sections over `D_μ` are constant along
the fibres of `ψ`
(`TauCeti.AffineGrassmannian.restrict_eval_eq_restrict_eval_of_demazureResolution`), and `ψ` is
surjective locally for the v-topology, so they descend to `Gr_{≤μ}`.

## Comparison with the paper

* Proposition 6.1 is the statement for a proper surjective perfectly finitely presented map of
  perfect schemes with connected geometric fibres. Remark 8.5 and the text after Theorem 8.8 apply
  it to `ψ`. Here only the case of `ψ` is proved. The geometric input is that natural functions on
  the fibres of `ψ` are constant, instead of properness and the connectedness of the fibres.
* A vector bundle is a Cartesian module on the functor of points whose values are finite projective.
  Its rank need not be constant; the vector bundles of constant rank `r` are those which satisfy
  `TauCeti.PointModule.IsVectorBundle` for `r`. If the functor is represented by a perfect scheme,
  these are the vector bundles on this scheme.

## Main definitions

* `TauCeti.AffineGrassmannian.perfectDemazureResolutionToSchubert p μ`: the map `ψ`.
* `TauCeti.AffineGrassmannian.perfectDemazureResolutionPullbackFullyFaithful p μ`: the pullback of
  vector bundles along `ψ` is fully faithful.

## Main results

* `TauCeti.AffineGrassmannian.bijective_pullback_perfectDemazureResolutionToSchubert_map`: the
  statement on morphisms, where the target need not be a vector bundle.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Proposition 6.1, Remark 8.5 and Theorem 8.8.
-/

open CategoryTheory

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ}

/-- The Demazure resolution `ψ : D_μ → Gr_{≤μ}` on perfect rings with `p = 0`, the restriction of
`TauCeti.AffineGrassmannian.wittDemazureResolutionToSchubert`. -/
public noncomputable abbrev perfectDemazureResolutionToSchubert (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℕ) :
    ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
      wittDemazureResolution.{u} p n μ ⟶ perfectSchubertFunctor p n μ :=
  Functor.whiskerLeft _ (wittDemazureResolutionToSchubert p n μ)

section Chains

variable (p μ) in
/-- The Demazure resolution in terms of chains, as a map to the union `Gr_S` for `S = {μ}`. -/
private noncomputable def chainMap :
    demazureResolution.{u} p n μ ⟶ (wittTypeSubfunctor p n {μ}).toFunctor :=
  (demazureResolutionIso p n μ).hom ≫ perfectDemazureResolutionToSchubert p μ ≫
    (perfectSchubertIso p μ).hom

/-- The map from chains to `Gr_{≤μ}` sends a chain to its last lattice. -/
private theorem chainMap_ι :
    chainMap p μ ≫ (wittTypeSubfunctor.{u} p n {μ}).ι = demazureResolutionEnd μ := by
  ext A c
  simp [chainMap]

/-- The Demazure resolution is v-locally surjective, in terms of chains. -/
private theorem isVLocallySurjective_chainMap : IsVLocallySurjective (chainMap.{u} p μ) := by
  refine isVLocallySurjective_iff.mpr fun A Λ ↦ ?_
  obtain ⟨B, f, hf, hc⟩ := exists_isVCover_and_demazureResolutionEnd_eq Λ.property
  exact ⟨_, inferInstance, B, f, hf, fun ⟨ν, hν⟩ ↦ by
    subst hν
    obtain ⟨c, hc⟩ := hc ⟨ν, rfl⟩
    exact ⟨c, Subtype.ext <| congr(($(chainMap_ι (p := p))).app _ c).trans hc⟩⟩

/-- Full faithfulness of the pullback to the Demazure resolution, in terms of chains. Morphisms
`N ⟶ M` are sections of the module of homomorphisms, and sections over the resolution are constant
along its fibres. -/
private theorem bijective_pullback_chainMap_map
    {N M : PointModule (wittTypeSubfunctor.{u} p n {μ}).toFunctor}
    (hN : N.IsCartesian) (hM : M.IsCartesian)
    [∀ (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor.{u} p n {μ}).toFunctor.obj A),
      Module.Finite A.obj (N.value x)]
    [∀ (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor.{u} p n {μ}).toFunctor.obj A),
      Module.Projective A.obj (N.value x)]
    [∀ (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor.{u} p n {μ}).toFunctor.obj A),
      Module.Flat A.obj (M.value x)] :
    Function.Bijective fun φ : N ⟶ M ↦ (PointModule.pullback (chainMap p μ)).map φ := by
  have (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor.{u} p n {μ}).toFunctor.obj A) :=
    hN.flat_value_internalHom M x
  refine hN.bijective_pullback_map <| (Function.bijective_iff_existsUnique _).mpr fun s ↦
    isVLocallySurjective_chainMap.existsUnique_pullbackSection_eq
      (hN.isCartesian_internalHom hM) fun _ _ c c' h ↦ ?_
  exact (restrict_eval_eq_restrict_eval_of_demazureResolution chainMap_ι
    (hN.isCartesian_internalHom hM) s h (Functor.map_id_apply _ _ _)).trans
      (PointModule.restrict_id _ _ _ _)

end Chains

public section

/-- **Pullback to the Demazure resolution is fully faithful, on morphisms** (Proposition 6.1 of
Bhatt and Scholze for the map `ψ : D_μ → Gr_{≤μ}`, see their Remark 8.5). Let `N` be a vector bundle
on `Gr_{≤μ}`, that is a Cartesian module with finite projective values, and let `M` be a Cartesian
module with flat values, for instance another vector bundle. Every morphism from the pullback of `N`
to the pullback of `M` along `ψ` is the pullback of a unique morphism `N ⟶ M`. -/
theorem bijective_pullback_perfectDemazureResolutionToSchubert_map
    {N M : PointModule (perfectSchubertFunctor.{u} p n μ)} (hN : N.IsCartesian)
    (hM : M.IsCartesian)
    [hfin : ∀ (A : PerfAlg.{u} p) (x : (perfectSchubertFunctor p n μ).obj A),
      Module.Finite A.obj (N.value x)]
    [hproj : ∀ (A : PerfAlg.{u} p) (x : (perfectSchubertFunctor p n μ).obj A),
      Module.Projective A.obj (N.value x)]
    [hflat : ∀ (A : PerfAlg.{u} p) (x : (perfectSchubertFunctor p n μ).obj A),
      Module.Flat A.obj (M.value x)] :
    Function.Bijective fun φ : N ⟶ M ↦
      (PointModule.pullback (perfectDemazureResolutionToSchubert p μ)).map φ := by
  -- This is the statement for chains, up to the isomorphisms of functors with `D_μ` in terms of
  -- chains and with the union `Gr_S` for `S = {μ}`.
  let τ := (perfectSchubertIso.{u} p μ).inv
  have (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor p n {μ}).toFunctor.obj A) :
      Module.Flat A.obj (((PointModule.pullback τ).obj M).value x) := hflat A (τ.app A x)
  have (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor p n {μ}).toFunctor.obj A) :
      Module.Finite A.obj (((PointModule.pullback τ).obj N).value x) := hfin A (τ.app A x)
  have (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor p n {μ}).toFunctor.obj A) :
      Module.Projective A.obj (((PointModule.pullback τ).obj N).value x) := hproj A (τ.app A x)
  exact PointModule.bijective_pullback_map_of_comp_eq (σ := (demazureResolutionIso p n μ).inv)
    (η := chainMap p μ) (τ := τ) (by simp [τ, chainMap])
      (bijective_pullback_chainMap_map (hN.pullback τ) (hM.pullback τ))

variable (p μ) in
/-- **Pullback of vector bundles to the Demazure resolution is fully faithful** (Proposition 6.1 of
Bhatt and Scholze for the map `ψ : D_μ → Gr_{≤μ}`, see their Remark 8.5). The vector bundles are
the Cartesian modules with finite projective values. In particular a vector bundle on `Gr_{≤μ}` is
determined by its pullback to `D_μ`, up to unique isomorphism. -/
noncomputable def perfectDemazureResolutionPullbackFullyFaithful :
    (ObjectProperty.ι (fun M : PointModule (perfectSchubertFunctor.{u} p n μ) ↦
      M.IsCartesian ∧ ∀ (A : PerfAlg.{u} p) (x : (perfectSchubertFunctor p n μ).obj A),
        Module.Finite A.obj (M.value x) ∧ Module.Projective A.obj (M.value x)) ⋙
          PointModule.pullback (perfectDemazureResolutionToSchubert p μ)).FullyFaithful :=
  Nonempty.some <| Functor.FullyFaithful.nonempty_iff_map_bijective _ |>.mpr fun N M ↦ by
    obtain ⟨hN, hN'⟩ := N.property
    obtain ⟨hM, hM'⟩ := M.property
    have (A : PerfAlg.{u} p) (x) := (hN' A x).1
    have (A : PerfAlg.{u} p) (x) := (hN' A x).2
    have (A : PerfAlg.{u} p) (x) := (hM' A x).2
    exact (bijective_pullback_perfectDemazureResolutionToSchubert_map hN hM).comp
      ((ObjectProperty.fullyFaithfulι _).map_bijective _ _)

end

end TauCeti.AffineGrassmannian
