/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.FiberCoordinate
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Pullback
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Pullback
import TauCeti.CategoryTheory.Category.Pointed.FinPushout

/-!
# Pullbacks of finite tuples

If a quasicategory `C` has finite limits, then the quasicategory `tuple C` of finite tuples of
objects of `C` has pullbacks (`SSet.tuple.isGeometricSetup_univ`). The index set of a pullback is a
pushout of finite pointed sets, and its entries are limits of finite diagrams in `C`, formed by all
entries which are sent to a given element of this pushout. These diagrams need not be cospans, so
pullbacks in `C` do not suffice: the pullback of the diagonal `x ⟶ (y, y)` of a pair of parallel
maps along the fold `y ⟶ (y, y)` is their equalizer. We state the existence of finite limits as the
existence of pullbacks and of a terminal object.

## References

* J. Lurie, *Higher Algebra*, §2.4.3.
* J. Lurie, *Higher Topos Theory*, Corollary 4.4.2.4.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace SSet

namespace tuple

variable {C : SSet.{u}} [Quasicategory C]

/-- **Pullbacks of tuples.** If `C` has pullbacks and a terminal object, then `tuple C` has
pullbacks. -/
theorem isGeometricSetup_univ (hC : IsGeometricSetup C Set.univ)
    (ht : ∃ x, C.IsTerminalVertex x) : IsGeometricSetup (tuple C) Set.univ := by
  rw [isGeometricSetup_univ_iff] at hC ⊢
  intro q
  obtain ⟨c₀, hc₀⟩ := nerve.exists_isLimit_horn₂₂ (q ≫ proj C)
  obtain ⟨b, hq, hb⟩ : ∃ b : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ finPointedOp.{u},
      q ≫ proj C = join.inr _ _ ≫ b ∧ IsLimitCone b :=
    ⟨_, (slice.objEquiv c₀).property.symm, (slice.isLimit_iff_isLimitCone c₀).1 hc₀⟩
  have hlim (x) (hx : IsElement b x) := slice.exists_isLimit_of_finite
    (fun p ↦ let ⟨σ, hσ, h⟩ := hC p; ⟨_, (isPullbackSquare_iff_isLimit hσ).1 h⟩) ht
    ((Coordinate.fiber hx).diagram q hq)
  choose d hd using hlim
  obtain ⟨c, -, hcq, hc, -⟩ := exists_isLimitCone q hq hb (fun x hx ↦ Coordinate.fiber hx)
    (fun x hx ↦ (slice.objEquiv (d x hx)).val) (fun x hx ↦ (slice.objEquiv (d x hx)).property)
    (fun x hx ↦ (slice.isLimit_iff_isLimitCone _).1 (hd x hx))
  refine ⟨square.coneIso.inv ≫ c, ?_, ?_⟩
  · rw [square.cospan_def, Iso.hom_inv_id_assoc, hcq]
  · rwa [← isLimitCone_coneIso_hom_comp_iff, Iso.hom_inv_id_assoc]

end tuple

end SSet
