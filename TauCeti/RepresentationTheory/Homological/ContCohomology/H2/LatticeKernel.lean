/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice

/-!
# Kernel of the coordinate map on continuous degree two

When the integers are dense in the scalar ring, alternating evaluation is
determined by its values on coordinate vectors. Thus the kernel of the
coordinate map consists precisely of classes of symmetric cocycles.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

variable {R ι M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Finite ι] [LinearOrder ι] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [T2Space M] [Module R M] [ContinuousSMul R M]
  [DistribMulAction (Multiplicative (ι → R)) M]
  [ContinuousSMul (Multiplicative (ι → R)) M]
  (ht : ∀ (g : Multiplicative (ι → R)) (m : M), g • m = m)
  (hd : DenseRange (Int.cast : ℤ → R))


include hd in
theorem H2.alternate_eq_zero_of_basis (x : H2 (Multiplicative (ι → R)) M)
    (h : Multiplicative (ι → R)) (he : ∀ i, H2.alternate ht (ofAdd (Pi.single i 1)) h x = 0)
    (g : Multiplicative (ι → R)) : H2.alternate ht g h x = 0 := by
  let := Fintype.ofFinite ι
  let z : Z1 (Multiplicative (ι → R)) M := ⟨fun a ↦ H2.alternate ht a h x,
    mem_Z1_iff.mpr ⟨(H2.continuous_alternate ht x).comp
      (continuous_id.prodMk continuous_const), fun a b ↦ by
        simp only [H2.alternate_mul_left, ht, add_comm]⟩⟩
  have hz : (latticeH1Equiv ht hd) z = 0 := by
    ext i
    rw [latticeH1Equiv_mk]
    exact he i
  have hz' := (H1pi_eq_zero_iff.mp ((map_eq_zero_iff _ (latticeH1Equiv ht hd).injective).mp hz))
  obtain ⟨m, hm⟩ := mem_B1_iff.mp hz'
  exact (hm g).symm.trans (by rw [ht, sub_self])

include hd in
theorem latticeH2Eval_eq_zero_iff (z : Z2 (Multiplicative (ι → R)) M) :
    latticeH2Eval ht z = 0 ↔ ∀ g h, z.val (g, h) = z.val (h, g) := by
  constructor
  · intro hz g h
    apply sub_eq_zero.mp
    rw [← H2.alternate_mk ht]
    apply H2.alternate_eq_zero_of_basis ht hd
    intro i
    rw [H2.alternate_swap, neg_eq_zero]
    apply H2.alternate_eq_zero_of_basis ht hd
    intro j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact (latticeH2Eval_apply ht z ⟨(j, i), hji⟩).symm.trans (congrFun hz _)
    · exact H2.alternate_self ht _ _
    · rw [H2.alternate_swap, neg_eq_zero]
      exact (latticeH2Eval_apply ht z ⟨(i, j), hij⟩).symm.trans (congrFun hz _)
  · intro hs
    ext q
    rw [latticeH2Eval_mk, hs, sub_self, Pi.zero_apply]

end TauCeti.ContCohomology
