/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.LaurentDiagonal
public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# The logarithmic q-de Rham complex of an adic Laurent algebra

Use the ordered Laurent coordinates and the diagonal operators given by
signed q-integers. At each monomial the differential is the scalar Koszul
differential on its list of q-integers.
-/

public noncomputable section

namespace TauCeti.QTorus

open AddMonoidAlgebra QCrys TauCeti.ExteriorAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
  (q : Rˣ) (ι : Type*) [LinearOrder ι]

/-- The logarithmic q-de Rham complex of the completed group algebra of the lattice. -/
abbrev completedLogComplex :=
  koszulCochainComplex (adicLogDerivative I q (ι := ι))
    (fun i j _ ↦ adicLogDerivative_commute I q i j)

local notation "K" => completedLogComplex I q ι

theorem completedLogComplex_d_apply (n : ℤ) (x : (K).X n) (J : Finset ι) :
    ((K).d n (n + 1) x).val J =
      ∑ i ∈ J, basisEraseSign i J • adicLogDerivative I q i (x.val (J.erase i)) := by
  erw [koszulCochainComplex_d_apply _ _ rfl, koszulCochainDifferential_apply]

theorem completedLogComplex_d_coeff (n : ℤ) (x : (K).X n) (J : Finset ι) (m : ι → ℤ) :
    completedCoeff I m (((K).d n (n + 1) x).val J) =
      ∑ i ∈ J, basisEraseSign i J •
        (laurentQInteger q (m i) * completedCoeff I m (x.val (J.erase i))) := by
  simp only [completedLogComplex_d_apply, map_sum, map_zsmul_unit, completedCoeff_adicLogDerivative]

theorem completedLogComplex_d_singleton (x : (K).X 0) (i : ι) :
    ((K).d 0 1 x).val {i} = adicLogDerivative I q i (x.val ∅) := by
  have h := completedLogComplex_d_apply I q ι 0 x {i}
  have he : ({i} : Finset ι).filter (fun j ↦ j < i) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hlt⟩
    exact lt_irrefl _ hlt
  simpa [basisEraseSign_eq_neg_one_pow_card_filter_lt, he] using h

theorem completedLogComplex_d_monomial (x : (K).X 0) (i : ι) (m : ι → ℤ) (r : R)
    (hx : x.val ∅ = I.extendedIdealToCompletionₐ _ (single m r)) :
    ((K).d 0 1 x).val {i} =
      I.extendedIdealToCompletionₐ _ (single m (laurentQInteger q (m i) * r)) := by
  rw [completedLogComplex_d_singleton, hx, adicLogDerivative_single]

end TauCeti.QTorus
