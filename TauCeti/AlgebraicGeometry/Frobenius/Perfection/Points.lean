/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift

/-!
# The points of the perfection on perfect rings

Let `X` be a scheme over `𝔽_p`. The perfection `X^perf` and `X` have the same points on perfect
rings: the maps of functors of points induced by the structure morphism `X^perf ⟶ X` and by the
projections `X^perf ⟶ X` to the stages of the Frobenius tower are isomorphisms.

## Main declarations

* `TauCeti.isIso_perfectPointsMap_fromPerfection` and
  `TauCeti.isIso_perfectPointsMap_fromPerfectionStage`: these maps are isomorphisms.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

/-- The maps of functors of points on perfect rings are compatible with composition. -/
theorem perfectPointsMap_comp (p : ℕ) {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    perfectPointsMap p (g ≫ h) = perfectPointsMap p g ≫ perfectPointsMap p h := by
  rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, ← Functor.map_comp]

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0)

/-- The structure morphism `X^perf ⟶ X` of the perfection is an isomorphism on points on perfect
rings. -/
instance isIso_perfectPointsMap_fromPerfection :
    IsIso (perfectPointsMap p (X.fromPerfection p hX)) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
    (Scheme.bijective_comp_fromPerfection (T := Spec A.obj))

/-- The projection from the perfection of `X` to a stage of the Frobenius tower of `X` is an
isomorphism on points on perfect rings. -/
instance isIso_perfectPointsMap_fromPerfectionStage (n : ℕ) :
    IsIso (perfectPointsMap p (X.fromPerfectionStage p hX n)) := by
  -- The `n`-fold Frobenius of `X^perf` is an isomorphism, and followed by the projection it is the
  -- structure morphism of the perfection.
  let F := (X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n
  have h : perfectPointsMap p F ≫ perfectPointsMap p (X.fromPerfectionStage p hX n) =
      perfectPointsMap p (X.fromPerfection p hX) := by
    rw [← perfectPointsMap_comp, Scheme.iterateFrobenius_comp_fromPerfectionStage]
  have : IsIso (perfectPointsMap p F ≫ perfectPointsMap p (X.fromPerfectionStage p hX n)) :=
    h ▸ inferInstance
  exact .of_isIso_comp_left (perfectPointsMap p F) _

end TauCeti
