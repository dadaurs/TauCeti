/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation

/-!
# Cancellation of final maps

If `f : K ⟶ L` is a final map to a quasicategory, then a composite `f ≫ g` with values in a
quasicategory is final if and only if `g` is (`SSet.IsFinal.comp_iff`). In particular, a right
fibration of quasicategories which has a final section is a trivial fibration
(`SSet.RightFibration.rlp_monomorphisms_of_isFinal_section`).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.1.1.3 and 4.1.2.5.
-/

public section

open CategoryTheory MorphismProperty

universe u

namespace SSet

variable {K L M : SSet.{u}}

/-- A composite with a final map on the left is final exactly when the second map is. -/
theorem IsFinal.comp_iff [Quasicategory L] [Quasicategory M] {f : K ⟶ L} (hf : IsFinal f)
    (g : L ⟶ M) : IsFinal (f ≫ g) ↔ IsFinal g := by
  obtain ⟨X, i, q, hi, hq, rfl⟩ := (isFinal_iff_exists_rightAnodyneExtensions_comp f).1 hf
  rw [Category.assoc, rightAnodyneExtensions.isFinal_comp_iff hi,
    isFinal_precomp_iff_of_rlp_monomorphisms hq]

/-- A right fibration of quasicategories which has a final section is a trivial fibration. -/
theorem RightFibration.rlp_monomorphisms_of_isFinal_section [Quasicategory L] [Quasicategory M]
    (p : L ⟶ M) [RightFibration p] {s : M ⟶ L} (hs : IsFinal s) (h : s ≫ p = 𝟙 M) :
    (monomorphisms SSet.{u}).rlp p := by
  rw [← RightFibration.isFinal_iff_rlp_monomorphisms, ← hs.comp_iff, h]
  exact rightAnodyneExtensions.isFinal (rightAnodyneExtensions.id_mem _)

end SSet
