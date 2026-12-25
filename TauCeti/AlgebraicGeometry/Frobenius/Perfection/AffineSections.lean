/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalHomeomorphism

/-!
# Universal homeomorphisms in characteristic `p` on sections over affine opens

Let `f : X ⟶ Y` be a universal homeomorphism, and suppose that the prime `p` vanishes on `X`. For an
affine open `U` of `Y` the map `Γ(Y, U) → Γ(X, f⁻¹ U)` is `p`-radical: every function on `f⁻¹ U` has
a `p ^ n`-th power which comes from `U`, and the kernel consists of nilpotent functions. In
particular this holds for the structure morphism `X^perf ⟶ X` of the perfection.

## Main results

* `AlgebraicGeometry.IsAffineOpen.isPRadical_app`: the map on sections over an affine open is
  `p`-radical.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Section 3.
* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms in characteristic `p`.
-/

public section

universe u

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a universal homeomorphism, for example the structure morphism of the
perfection, and suppose that the prime `p` vanishes on `X`. Then the map on sections over an affine
open of `Y` is `p`-radical. -/
theorem IsAffineOpen.isPRadical_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {U : Y.Opens} (hU : IsAffineOpen U) :
    IsPRadical (f.app U).hom p :=
  have := hU.isUniversalHomeomorphism_specMap_app f
  CommRingCat.isPRadical_of_isUniversalHomeomorphism _ (Scheme.natCast_app_eq_zero hX _)

end AlgebraicGeometry
