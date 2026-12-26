/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Trivialization
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Trivializing a finite locally free sheaf near a point

A finite locally free sheaf on a scheme `X` is free of finite rank on an open neighbourhood of
each point (`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_exists_iso_free`).
This file shows that the neighbourhood can be given a prescribed shape. Let `f : X ⟶ S` be a
morphism that induces the topology of `X`: a closed immersion, or more generally a morphism that
is a topological embedding. For a basis `B` of opens of `S`, the preimages `f⁻¹(V)` of its members
form a basis of the topology of `X`, and a trivialization over an open subset restricts to every
smaller one (`AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_range_subset`). So
every point of `X` has a neighbourhood of the form `f⁻¹(V)` over which the sheaf is free
(`AlgebraicGeometry.Scheme.Modules.exists_mem_pullback_iso_free_of_isBasis`). For `S = Spec R` one
may take for `B` the basic opens `D(g)`.

The same holds on perfections. Let `Z` be a scheme over `𝔽_p` and `j : Z ⟶ S` a morphism that
induces the topology of `Z`. The perfection `Z^perf ⟶ Z` is a homeomorphism, so `Z^perf ⟶ S`
induces the topology of `Z^perf`, and the perfection of the open subscheme `j⁻¹(V)` of `Z` maps
into the preimage of `V` in `Z^perf`. Hence a finite locally free sheaf on `Z^perf` is free on the
perfection of `j⁻¹(V)`, for some member `V` of `B` containing the image of a given point
(`AlgebraicGeometry.Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis`).

A trivialization over the preimage of an open subset of `S` can be compared with objects on other
schemes over `S` after restricting all of them over the same open subset. This is how a vector
bundle on a closed subscheme, or on its perfection, is trivialized compatibly with a localization
of the base.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_mem_pullback_iso_free`: every point has
  an affine open neighbourhood on which a finite locally free module is free of finite rank;
* `AlgebraicGeometry.Scheme.Modules.exists_mem_pullback_iso_free_of_isBasis`: a finite locally
  free module is free over `f⁻¹(V)` for some member `V` of a basis of opens of `S` containing the
  image of a given point, when `f : X ⟶ S` induces the topology of `X`;
* `AlgebraicGeometry.Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis`: the
  version for a finite locally free module on the perfection;
* `AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_pullback_iso_free` and
  `AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_pullback_perfection_iso_free`: the cases
  of the basic opens of `Spec R`.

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

/-- Every point of a scheme has an affine open neighbourhood over which a given finite locally
free module is free of finite rank. -/
theorem exists_isAffineOpen_mem_pullback_iso_free (hM : isFiniteLocallyFree X M) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ n : Type u, Finite n ∧
      Nonempty ((pullback U.ι).obj M ≅ SheafOfModules.free n) := by
  obtain ⟨V, hxV, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free M).mp hM x
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  exact ⟨U, hU, hxU, I, hI, nonempty_pullback_iso_free_of_range_subset
    (((restrictFunctorIsoPullback V.ι).app M).symm ≪≫ e) _ (U.range_ι.trans_subset hUV)⟩

/-- Let `f : X ⟶ S` be a morphism that induces the topology of `X`, for instance a closed
immersion, and `B` a basis of opens of `S`, for instance the affine opens. Every point `x` of `X`
has a neighbourhood of the form `f⁻¹(V)`, for a member `V` of `B`, over which a given finite
locally free module is free of finite rank. -/
theorem exists_mem_pullback_iso_free_of_isBasis (hM : isFiniteLocallyFree X M) {S : Scheme.{u}}
    (f : X ⟶ S) (hf : IsInducing f) {B : Set S.Opens} (hB : TopologicalSpace.Opens.IsBasis B)
    (x : X) :
    ∃ V ∈ B, f x ∈ V ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback (f ⁻¹ᵁ V).ι).obj M ≅ SheafOfModules.free I) := by
  obtain ⟨U, -, hxU, I, hI, ⟨e⟩⟩ := exists_isAffineOpen_mem_pullback_iso_free hM x
  -- The preimages of the members of `B` form a basis of `X`, so one lies between `x` and `U`.
  obtain ⟨_, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, hxV, hVU⟩ :=
    (hf.isTopologicalBasis hB).exists_subset_of_mem_open hxU U.isOpen
  exact ⟨V, hV, hxV, I, hI, nonempty_pullback_iso_free_of_range_subset e _
    ((Opens.range_ι _).trans_subset hVU)⟩

/-- Let `f : X ⟶ Spec R` be a morphism that induces the topology of `X`, for instance a closed
immersion. Every point `x` of `X` has a neighbourhood of the form `f⁻¹(D(g))`, for a basic open
`D(g)` of `Spec R`, over which a given finite locally free module is free of finite rank. -/
theorem exists_mem_basicOpen_pullback_iso_free (hM : isFiniteLocallyFree X M) {R : Type u}
    [CommRing R] (f : X ⟶ Spec (.of R)) (hf : IsInducing f) (x : X) :
    ∃ g : R, f x ∈ PrimeSpectrum.basicOpen g ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback (f ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι).obj M ≅ SheafOfModules.free I) := by
  obtain ⟨_, ⟨g, rfl⟩, h⟩ :=
    exists_mem_pullback_iso_free_of_isBasis hM f hf PrimeSpectrum.isBasis_basic_opens x
  exact ⟨g, h⟩

section Perfection

open TauCeti.AlgebraicGeometry

variable {Z : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hZ : (p : Γ(Z, ⊤)) = 0)
  {N : (Z.perfection p hZ).Modules}

/-- Let `Z` be a scheme over `𝔽_p`, `j : Z ⟶ S` a morphism that induces the topology of `Z`, for
instance a closed immersion, and `B` a basis of opens of `S`, for instance the affine opens. For
every point `z` of `Z`, a given finite locally free module on the perfection of `Z` is free of
finite rank on the perfection of the open subscheme `j⁻¹(V)` of `Z`, for some member `V` of `B`
containing `j z`. -/
theorem exists_mem_pullback_perfection_iso_free_of_isBasis {S : Scheme.{u}}
    (j : Z ⟶ S) (hj : IsInducing j) {B : Set S.Opens} (hB : TopologicalSpace.Opens.IsBasis B)
    (hN : isFiniteLocallyFree (Z.perfection p hZ) N) (z : Z) :
    ∃ V ∈ B, j z ∈ V ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback ((j ⁻¹ᵁ V).ι.perfection p
        (natCast_eq_zero_of_hom (j ⁻¹ᵁ V).ι hZ) hZ)).obj N ≅ SheafOfModules.free I) := by
  obtain ⟨z, rfl⟩ := (Z.fromPerfection p hZ).surjective z
  obtain ⟨V, hV, hzV, I, hI, ⟨e⟩⟩ := exists_mem_pullback_iso_free_of_isBasis hN
    (Z.fromPerfection p hZ ≫ j)
    (hj.comp (IsUniversalHomeomorphism.isHomeomorph (Z.fromPerfection p hZ)).isInducing) hB z
  refine ⟨V, hV, hzV, I, hI, nonempty_pullback_iso_free_of_range_subset e _ ?_⟩
  rintro _ ⟨y, rfl⟩
  -- The preimage of `V` in `Z^perf` is the preimage of `j⁻¹(V)` under `Z^perf ⟶ Z`, and the
  -- perfection of the inclusion of `j⁻¹(V)` lies over that inclusion.
  refine (Hom.mem_preimage (f := Z.fromPerfection p hZ) (U := j ⁻¹ᵁ V)).2 ?_
  rw [← Hom.comp_apply, Hom.perfection_fromPerfection, Hom.comp_apply]
  exact Subtype.property _

/-- Let `Z` be a scheme over `𝔽_p` and `j : Z ⟶ Spec R` a morphism that induces the topology of
`Z`, for instance a closed immersion. For every point `z` of `Z`, a given finite locally free
module on the perfection of `Z` is free of finite rank on the perfection of the open subscheme
`j⁻¹(D(g))` of `Z`, for some basic open `D(g)` of `Spec R` containing `j z`. -/
theorem exists_mem_basicOpen_pullback_perfection_iso_free {R : Type u} [CommRing R]
    (j : Z ⟶ Spec (.of R)) (hj : IsInducing j)
    (hN : isFiniteLocallyFree (Z.perfection p hZ) N) (z : Z) :
    ∃ g : R, j z ∈ PrimeSpectrum.basicOpen g ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback ((j ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι.perfection p
        (natCast_eq_zero_of_hom (j ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι hZ) hZ)).obj N ≅
          SheafOfModules.free I) := by
  obtain ⟨_, ⟨g, rfl⟩, h⟩ := exists_mem_pullback_perfection_iso_free_of_isBasis p hZ j hj
    PrimeSpectrum.isBasis_basic_opens hN z
  exact ⟨g, h⟩

end Perfection

end AlgebraicGeometry.Scheme.Modules
