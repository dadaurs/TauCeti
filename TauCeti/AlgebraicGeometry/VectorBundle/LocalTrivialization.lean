/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Trivializing a finite locally free sheaf over the preimage of a basic open

A finite locally free sheaf on a scheme `X` is free of finite rank on an open neighbourhood of
each point (`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_exists_iso_free`).
This file shows that the neighbourhood can be given a prescribed shape. Let `f : X ⟶ Spec R` be a
morphism that induces the topology of `X`: a closed immersion, or more generally a morphism that
is a topological embedding. The preimages `f⁻¹(D(g))` of the basic opens of `Spec R` then form a
basis of the topology of `X`, so every point of `X` has a neighbourhood of the form `f⁻¹(D(g))`
over which the sheaf is free
(`AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_pullback_iso_free`).

The same holds on perfections. Let `Z` be a scheme over `𝔽_p` and `j : Z ⟶ Spec R` a morphism
that induces the topology of `Z`. The perfection `Z^perf ⟶ Z` is a homeomorphism, so
`Z^perf ⟶ Spec R` induces the topology of `Z^perf`, and the perfection of the open subscheme
`j⁻¹(D(g))` of `Z` maps into the preimage of `D(g)` in `Z^perf`. Hence a finite locally free sheaf
on `Z^perf` is free on the perfection of `j⁻¹(D(g))`, for some `D(g)` containing the image of a
given point
(`AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_pullback_perfection_iso_free`).

A trivialization over a neighbourhood cut out by a function on `Spec R` can be compared with
objects on other schemes over `Spec R` after restricting all of them over the same basic open
`D(g)`. This is how a vector bundle on a closed subscheme of `Spec R`, or on its perfection, is
trivialized compatibly with a localization of the base.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_range_subset`: a module that is
  free over an open subset has a free pullback along every morphism with image in that subset;
* `AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_pullback_iso_free`: a finite locally free
  sheaf is free over `f⁻¹(D(g))` for some basic open `D(g)` containing the image of a given point,
  when `f : X ⟶ Spec R` induces the topology of `X`;
* `AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_pullback_perfection_iso_free`: the
  version for a finite locally free sheaf on the perfection.

## References

* [The Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6), locally free sheaves.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1 and Lemma 3.4, for the perfection of a scheme over `𝔽_p`.
-/

public section

open CategoryTheory Topology

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- A module that is free over an open subset `U` has a free pullback along every morphism whose
image lies in `U`. -/
theorem nonempty_pullback_iso_free_of_range_subset {U : X.Opens} {I : Type u}
    (e : (pullback U.ι).obj M ≅ SheafOfModules.free I) {T : Scheme.{u}} (g : T ⟶ X)
    (hg : Set.range g ⊆ U) : Nonempty ((pullback g).obj M ≅ SheafOfModules.free I) :=
  let h : T ⟶ U := IsOpenImmersion.lift U.ι g (by simpa using hg)
  ⟨(pullbackCongr (IsOpenImmersion.lift_fac U.ι g _)).symm.app M ≪≫
    ((pullbackComp h U.ι).app M).symm ≪≫ (pullback h).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I⟩

/-- Let `f : X ⟶ Spec R` be a morphism that induces the topology of `X`, for instance a closed
immersion. Every point `x` of `X` has a neighbourhood of the form `f⁻¹(D(g))`, for a basic open
`D(g)` of `Spec R`, over which a given finite locally free module is free of finite rank. -/
theorem exists_mem_basicOpen_pullback_iso_free (hM : isFiniteLocallyFree X M) {R : Type u}
    [CommRing R] (f : X ⟶ Spec (.of R)) (hf : IsInducing f) (x : X) :
    ∃ g : R, f x ∈ PrimeSpectrum.basicOpen g ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback (f ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι).obj M ≅ SheafOfModules.free I) := by
  obtain ⟨U, hxU, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free M).mp hM x
  -- The preimages of the basic opens form a basis of `X`, so one of them lies between `x` and `U`.
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hxg, hgU⟩ :=
    (hf.isTopologicalBasis PrimeSpectrum.isTopologicalBasis_basic_opens).exists_subset_of_mem_open
      hxU U.isOpen
  exact ⟨g, hxg, I, hI, nonempty_pullback_iso_free_of_range_subset
    (((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e) _ ((Opens.range_ι _).trans_subset hgU)⟩

open TauCeti.AlgebraicGeometry in
/-- Let `Z` be a scheme over `𝔽_p` and `j : Z ⟶ Spec R` a morphism that induces the topology of
`Z`, for instance a closed immersion. For every point `z` of `Z`, a given finite locally free
module on the perfection of `Z` is free of finite rank on the perfection of the open subscheme
`j⁻¹(D(g))` of `Z`, for some basic open `D(g)` of `Spec R` containing `j z`. -/
theorem exists_mem_basicOpen_pullback_perfection_iso_free {Z : Scheme.{u}} {R : Type u}
    [CommRing R] (j : Z ⟶ Spec (.of R)) (hj : IsInducing j) (p : ℕ) [Fact p.Prime]
    (hZ : (p : Γ(Z, ⊤)) = 0) {N : (Z.perfection p hZ).Modules}
    (hN : isFiniteLocallyFree (Z.perfection p hZ) N) (z : Z) :
    ∃ g : R, j z ∈ PrimeSpectrum.basicOpen g ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback ((j ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι.perfection p
        (natCast_eq_zero_of_hom (j ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι hZ) hZ)).obj N ≅
          SheafOfModules.free I) := by
  obtain ⟨z, rfl⟩ := (Z.fromPerfection p hZ).surjective z
  obtain ⟨g, hzg, I, hI, ⟨e⟩⟩ := exists_mem_basicOpen_pullback_iso_free hN
    (Z.fromPerfection p hZ ≫ j)
    (hj.comp (IsUniversalHomeomorphism.isHomeomorph (Z.fromPerfection p hZ)).isInducing) z
  refine ⟨g, hzg, I, hI, nonempty_pullback_iso_free_of_range_subset e _ ?_⟩
  rintro _ ⟨y, rfl⟩
  -- The preimage of `D(g)` in `Z^perf` is the preimage of `j⁻¹(D(g))` under `Z^perf ⟶ Z`, and the
  -- perfection of the inclusion of `j⁻¹(D(g))` lies over that inclusion.
  refine (Hom.mem_preimage (f := Z.fromPerfection p hZ)
    (U := j ⁻¹ᵁ PrimeSpectrum.basicOpen g)).2 ?_
  rw [← Hom.comp_apply, Hom.perfection_fromPerfection, Hom.comp_apply]
  exact Subtype.property _

end AlgebraicGeometry.Scheme.Modules
