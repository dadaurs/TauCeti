/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection

import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Morphisms to the perfection of a closed subscheme

Let `i : B ⟶ X` be a closed immersion of schemes over `𝔽_p`. A morphism from a perfect scheme `T` to
the perfection `X^perf` factors through `B^perf` exactly when its image in `X` lies in the image of
`i` (`AlgebraicGeometry.Scheme.exists_comp_perfection_eq_iff`). No other condition is needed since
`T` is reduced. So `B^perf` depends only on the underlying closed set, and its functor of points on
perfect schemes consists of the points of `X^perf` that lie over this set.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {B X T : Scheme.{u}} [T.IsPerfect p] {hB : (p : Γ(B, ⊤)) = 0}
  {hX : (p : Γ(X, ⊤)) = 0} {i : B ⟶ X} [IsClosedImmersion i]

/-- A morphism from a perfect scheme to `X^perf` factors through the perfection of a closed
subscheme `B` of `X` exactly when its image in `X` lies in `B`. -/
theorem exists_comp_perfection_eq_iff {x : T ⟶ X.perfection p hX} :
    (∃ y, y ≫ i.perfection p hB hX = x) ↔
      Set.range (x ≫ X.fromPerfection p hX) ⊆ Set.range i := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, Hom.perfection_fromPerfection, ← Category.assoc]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · intro h
    have := Scheme.IsPerfect.isReduced (X := T) (p := p)
    have hi : i.ker ≤ (x ≫ X.fromPerfection p hX).ker := by
      refine (IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl).trans
        (IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ (h.trans ?_))
      rw [Hom.support_ker]
      exact subset_closure
    refine ⟨(B.homPerfectionEquiv p hB T).symm (IsClosedImmersion.lift i _ hi),
      perfection_hom_ext ?_⟩
    rw [Category.assoc, Hom.perfection_fromPerfection, homPerfectionEquiv_symm_comp_assoc,
      IsClosedImmersion.lift_fac]

end AlgebraicGeometry.Scheme
