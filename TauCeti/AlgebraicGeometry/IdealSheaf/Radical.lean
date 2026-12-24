/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Ideal sheaves contained in a radical

On a quasi-compact scheme, an ideal sheaf `J` of finite type contained in the radical of an ideal
sheaf `I` has a power contained in `I`, as for finitely generated ideals of a ring. In terms of
closed subschemes: if every point of `V(I)` lies in `V(J)`, then `V(I)` is contained in some
infinitesimal neighbourhood `V(J ^ n)` of `V(J)`. On a Noetherian scheme every ideal sheaf is of
finite type.

Both hypotheses are needed, already for `I = 0`: on the disjoint union of the schemes
`Spec k[x]/(x ^ n)` take `J = (x)`, and on the spectrum of `k[x₁, x₂, …]/(x₁, x₂ ^ 2, x₃ ^ 3, …)`
take `J = (x₁, x₂, …)`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Proposition 7.14, for ideals of a Noetherian ring. The case of a finitely generated ideal of any
  commutative ring is Mathlib's `Ideal.exists_pow_le_of_le_radical_of_fg`.
-/

public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [CompactSpace X]

/-- On a quasi-compact scheme, an ideal sheaf of finite type contained in the radical of `I` has a
power contained in `I`, as for ideals (`Ideal.exists_pow_le_of_le_radical_of_fg`). -/
theorem exists_pow_le_of_le_radical_of_fg {I J : X.IdealSheafData} (h : J ≤ I.radical)
    (hJ : ∀ U : X.affineOpens, (J.ideal U).FG) : ∃ n : ℕ, J ^ n ≤ I := by
  obtain ⟨s, _, _, hs⟩ := X.exists_finite_affineOpens_cover (U := ⊤)
    (by simpa using isCompact_univ)
  let := Fintype.ofFinite s
  choose n hn using fun U : s ↦ Ideal.exists_pow_le_of_le_radical_of_fg
    ((ideal_mono h U.val).trans_eq (I.radical_ideal U.val)) (hJ U.val)
  -- The largest exponent works on all the finitely many affine opens of the cover.
  refine ⟨Finset.univ.sup n, le_of_iSup_eq_top (fun U : s ↦ U.val) (top_unique hs) fun U ↦ ?_⟩
  rw [ideal_pow, Pi.pow_apply]
  exact (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ U))).trans (hn U)

end AlgebraicGeometry.Scheme.IdealSheafData
