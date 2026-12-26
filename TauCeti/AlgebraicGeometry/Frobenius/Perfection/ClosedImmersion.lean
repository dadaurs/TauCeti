/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Immersion

/-!
# Morphisms to the perfection of a closed subscheme

Let `i : B ⟶ X` be a closed immersion of schemes over `𝔽_p`. A morphism from a reduced scheme `T` to
the perfection `X^perf` factors through `B^perf` exactly when its image in `X` lies in the image of
`i` (`AlgebraicGeometry.Scheme.exists_comp_perfection_eq_iff`). Perfect schemes are reduced, so
`B^perf` depends only on the underlying closed set, and its functor of points on perfect schemes
consists of the points of `X^perf` that lie over this set.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {B X T : Scheme.{u}} [IsReduced T] {hB : (p : Γ(B, ⊤)) = 0}
  {hX : (p : Γ(X, ⊤)) = 0} {i : B ⟶ X} [IsClosedImmersion i]

/-- A morphism from a reduced scheme, for instance a perfect one, to `X^perf` factors through the
perfection of a closed subscheme `B` of `X` exactly when its image in `X` lies in `B`. -/
theorem exists_comp_perfection_eq_iff {x : T ⟶ X.perfection p hX} :
    (∃ y, y ≫ i.perfection p hB hX = x) ↔
      Set.range (x ≫ X.fromPerfection p hX) ⊆ Set.range i := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, Hom.perfection_fromPerfection, ← Category.assoc]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · intro h
    -- The image of `x` lies in `B^perf`, since `X^perf ⟶ X` is injective and `B^perf ⟶ B` is
    -- surjective.
    have : IsClosedImmersion (i.perfection p hB hX) := i.isClosedImmersion_perfection p hX
    refine Hom.exists_comp_eq_of_isImmersion_of_range_subset _ _ ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ := h ⟨t, rfl⟩
    obtain ⟨b, rfl⟩ := (IsUniversalHomeomorphism.isHomeomorph (B.fromPerfection p hB)).surjective b
    refine ⟨b, (IsUniversalHomeomorphism.isHomeomorph (X.fromPerfection p hX)).injective ?_⟩
    rw [← Hom.comp_apply, Hom.perfection_fromPerfection, Hom.comp_apply, hb, Hom.comp_apply]

end AlgebraicGeometry.Scheme
