/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.LatticeKernel
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.SymmetricExtension

/-!
# The integer lattice in degree two

Abelian extensions of a finite free abelian group split by lifting the
standard basis. This identifies the alternating coefficients on the integer
lattice in the same conventions as on its p-adic completion.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

variable {ι M : Type*} [Finite ι] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction (Multiplicative (ι → ℤ)) M]
  [ContinuousSMul (Multiplicative (ι → ℤ)) M]
  (ht : ∀ (g : Multiplicative (ι → ℤ)) (m : M), g • m = m)

omit [ContinuousSMul (Multiplicative (ι → ℤ)) M] in
include ht in
theorem intLattice_symmetric_eq_zero (z : Z2 (Multiplicative (ι → ℤ)) M)
    (hs : ∀ g h, z.val (g, h) = z.val (h, g)) :
    (z : H2 (Multiplicative (ι → ℤ)) M) = 0 := by
  classical
  let := Fintype.ofFinite ι
  let := symmetricExtensionGroup ht z hs
  let π := symmetricExtensionProjection ht z hs
  choose a ha using fun i : ι ↦ symmetricExtensionProjection_surjective ht z hs
    (ofAdd (Pi.single i 1))
  let s : Multiplicative (ι → ℤ) →ₜ* M × Multiplicative (ι → ℤ) :=
    { toFun x := ∏ i, a i ^ x.toAdd i
      map_one' := by simp
      map_mul' x y := by simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
      continuous_toFun := continuous_of_discreteTopology }
  refine H2pi_eq_zero_of_section ht z hs s ?_
  ext x i
  change (π (∏ i, a i ^ x.toAdd i)).toAdd i = x.toAdd i
  simp only [map_prod, map_zpow, π, ha, toAdd_prod, toAdd_zpow, toAdd_ofAdd]
  simp [Finset.sum_apply, Pi.single_apply]

variable [LinearOrder ι] [T2Space M]

theorem intLatticeH2Eval_injective : Function.Injective (latticeH2Eval ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    have hd : DenseRange (Int.cast : ℤ → ℤ) :=
      Function.Surjective.denseRange fun n ↦ ⟨n, Int.cast_id⟩
    rw [latticeH2Eval_eq_zero_iff ht hd]
    exact intLattice_symmetric_eq_zero ht z

end TauCeti.ContCohomology
