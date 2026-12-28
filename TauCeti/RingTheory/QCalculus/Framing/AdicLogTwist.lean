/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogProduct

/-!
# The logarithmic commutation relation

Left multiplication by a function acts on coefficients. Right multiplication
twists the function by every direction in the support of the form. For the
i-th logarithmic differential the twist sends the i-th coordinate to q times
itself, with the signed power rule on Laurent monomials.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open PadicInt QTorus TauCeti.ExteriorAlgebra AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I)

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R (Fin d → ℤ))
local notation "L" => completedLogComplex I q (Fin d)
local notation "tw" => torusTwist d ht hp hq
local notation "prod" => torusFormProduct d ht hp hq

theorem torusTwist_singleton (j : Fin d) (x : Ω) :
    tw {j} x = completedAdicTorusAction ht hp hq (Multiplicative.ofAdd (Pi.single j 1)) x := by
  rw [torusTwist_eq, Finset.prod_singleton]

theorem torusTwist_monomial (j : Fin d) (m : Fin d → ℤ) (a : R) :
    tw {j} (I.extendedIdealToCompletionₐ _ (single m a)) =
      (↑(q ^ m j) : R) • I.extendedIdealToCompletionₐ _ (single m a) := by
  rw [torusTwist_singleton, completedAdicTorusAction_of, adicTorusAction_single,
    adicWeight_single, ← map_smul, smul_single, smul_eq_mul]

omit t in
private theorem degreeZero_support (x : (L).X (↑(0 : ℕ) : ℤ)) {J : Finset (Fin d)}
    (h : J ≠ ∅) : x.val J = 0 :=
  mem_koszulCochainsInt.mp x.property _ (by simpa using h)

theorem torusFormProduct_zero_right (m : ℕ) (x : (L).X (m : ℤ)) (y : (L).X (↑(0 : ℕ) : ℤ))
    (J : Finset (Fin d)) :
    (prod m 0 x y).val J = x.val J * tw J (y.val ∅) := by
  rw [torusFormProduct_apply, Finset.sum_eq_single ∅]
  · simp [basisEraseSign_eq_neg_one_pow_card_filter_lt]
  · intro T _ h
    rw [degreeZero_support d y h, map_zero, mul_zero, smul_zero]
  · simp

theorem torusFormProduct_zero_left (n : ℕ) (x : (L).X (↑(0 : ℕ) : ℤ)) (y : (L).X (n : ℤ))
    (J : Finset (Fin d)) :
    (prod 0 n x y).val J = x.val ∅ * y.val J := by
  rw [torusFormProduct_apply, Finset.sum_eq_single J]
  · simp [torusTwist_eq]
  · intro T hT h
    have hne : J \ T ≠ ∅ := fun e ↦
      h (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) (Finset.sdiff_eq_empty_iff_subset.mp e))
    rw [degreeZero_support d x hne, zero_mul, smul_zero]
  · simp

theorem torusFormProduct_dlog_monomial (j : Fin d) (m : Fin d → ℤ) (a : R)
    (x : (L).X (↑(1 : ℕ) : ℤ)) (y : (L).X (↑(0 : ℕ) : ℤ))
    (hy : y.val ∅ = I.extendedIdealToCompletionₐ _ (single m a)) :
    (prod 1 0 x y).val {j} = (↑(q ^ m j) : R) • (prod 0 1 y x).val {j} := by
  rw [torusFormProduct_zero_right, torusFormProduct_zero_left, hy, torusTwist_monomial,
    mul_smul_comm, mul_comm]

end TauCeti.IntegerLattice
