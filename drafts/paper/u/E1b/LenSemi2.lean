/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Length

/-!
# Lengths of images under semilinear maps

Let `σ : R → S` be a surjective ring homomorphism and `f` a `σ`-semilinear map from an `R`-module
`M` to an `S`-module `N`. The first isomorphism theorem identifies `P ⧸ (P ⊓ ker f)`, for a
submodule `P` of `M`, with the image `f(P)`. So its length over `R` is the length of `f(P)` over
`S`. For example `f` can be the projection from a module over a local ring `R` onto its reduction
modulo the maximal ideal, with `S` the residue field; then the length of `f(P)` is a dimension.

For submodules `X` and `Y` of a module, the quotient `Y ⧸ (Y ⊓ X)` is written
`↥Y ⧸ X.comap Y.subtype`.

## Main results

* `LinearMap.length_quotient_comap_ker`: the length of `P ⧸ (P ⊓ ker f)` is that of `f(P)`.
* `LinearMap.length_map_eq_length_quotient_add`: if `ker f ≤ P ≤ Q`, the length of `f(Q)` is the sum
  of those of `Q ⧸ P` and `f(P)`.
* `LinearMap.length_comap_quotient_comap`: along a surjective map `f`, the quotient of the preimages
  of two submodules has the same length as their quotient.
-/

public section

namespace LinearMap

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module S N] {σ : R →+* S} [RingHomSurjective σ]

/-- **First isomorphism theorem for lengths.** For a semilinear map `f` along a surjective ring
homomorphism `R → S` and a submodule `P` of its source, the length of `P ⧸ (P ⊓ ker f)` over `R` is
the length of the image of `P` over `S`. -/
theorem length_quotient_comap_ker (f : M →ₛₗ[σ] N) (P : Submodule R M) :
    Module.length R (↥P ⧸ (ker f).comap P.subtype) = Module.length S ↥(P.map f) := by
  let g : ↥P →ₛₗ[σ] ↥(P.map f) := f.restrict fun x hx ↦ Submodule.mem_map_of_mem hx
  have hg : ker g = (ker f).comap P.subtype := by
    ext x
    simp [g, Subtype.ext_iff]
  refine length_eq_of_bijective (((ker f).comap P.subtype).liftQ g hg.ge)
    ⟨ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hg.le), ?_⟩
  rw [← range_eq_top, Submodule.range_liftQ, range_eq_top]
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- For a semilinear map `f` along a surjective ring homomorphism `R → S` and submodules `P ≤ Q` of its
source that contain the kernel of `f`, the length of `f(Q)` over `S` is the length of `Q ⧸ P` over `R`
plus the length of `f(P)` over `S`. -/
theorem length_map_eq_length_quotient_add {f : M →ₛₗ[σ] N} {P Q : Submodule R M} (hP : ker f ≤ P)
    (hPQ : P ≤ Q) :
    Module.length S ↥(Q.map f) =
      Module.length R (↥Q ⧸ P.comap Q.subtype) + Module.length S ↥(P.map f) := by
  rw [← f.length_quotient_comap_ker, ← f.length_quotient_comap_ker,
    TauCeti.length_quotient_comap_subtype_eq_add hP hPQ, add_comm]

/-- For a surjective semilinear map `f` along a surjective ring homomorphism `R → S` and submodules
`X` and `Y` of its target, the quotient `f⁻¹(Y) ⧸ (f⁻¹(Y) ⊓ f⁻¹(X))` over `R` has the same length as
`Y ⧸ (Y ⊓ X)` over `S`. -/
theorem length_comap_quotient_comap {f : M →ₛₗ[σ] N} (hf : Function.Surjective f)
    (X Y : Submodule S N) :
    Module.length R (↥(Y.comap f) ⧸ (X.comap f).comap (Y.comap f).subtype) =
      Module.length S (↥Y ⧸ X.comap Y.subtype) := by
  have h := (X.mkQ.comp f).length_quotient_comap_ker (Y.comap f)
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective hf, TauCeti.length_map_mkQ,
    ker_comp, Submodule.ker_mkQ] at h

end LinearMap
