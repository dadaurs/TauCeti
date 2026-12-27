/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.LatticeKernel
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.SymmetricExtension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Split

/-!
# Continuous degree two on a finite free p-adic lattice

For compact totally disconnected coefficients with trivial action, every symmetric
continuous two-cocycle is a coboundary. Indeed, the associated abelian extension
is compact and totally disconnected, so the projection onto the lattice splits.

For topological modules over the p-adic integers, alternating evaluation on pairs
of coordinate vectors therefore computes all of continuous degree two.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {ι M : Type*} [Finite ι]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  (ht : ∀ (g : Multiplicative (ι → ℤ_[p])) (m : M), g • m = m)

omit [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M] in
include ht in
theorem padicLattice_symmetric_eq_zero (z : Z2 (Multiplicative (ι → ℤ_[p])) M)
    (hs : ∀ g h, z.val (g, h) = z.val (h, g)) :
    (z : H2 (Multiplicative (ι → ℤ_[p])) M) = 0 := by
  let := symmetricExtensionGroup ht z hs
  have := symmetricExtension_topological ht z hs
  obtain ⟨s, e⟩ := ContinuousMonoidHom.exists_continuousMonoidHom_comp_eq_id_pi_padicInt
    (symmetricExtensionProjection ht z hs) (symmetricExtensionProjection_surjective ht z hs)
  exact H2pi_eq_zero_of_section ht z hs s e

variable [LinearOrder ι] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M] [T2Space M]

theorem padicLatticeH2Eval_injective : Function.Injective (latticeH2Eval ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [latticeH2Eval_eq_zero_iff ht PadicInt.denseRange_intCast]
    exact padicLattice_symmetric_eq_zero ht z

/-- Continuous second cohomology with trivial compact totally disconnected
p-adic module coefficients, in increasing-pair coordinates. -/
def padicLatticeH2Equiv :
    H2 (Multiplicative (ι → ℤ_[p])) M ≃+ ({q : ι × ι // q.1 < q.2} → M) :=
  AddEquiv.ofBijective (latticeH2Eval ht)
    ⟨padicLatticeH2Eval_injective ht, latticeH2Eval_surjective ht⟩

@[simp]
theorem padicLatticeH2Equiv_apply (x : H2 (Multiplicative (ι → ℤ_[p])) M) :
    padicLatticeH2Equiv ht x = latticeH2Eval ht x := (rfl)

@[simp]
theorem padicLatticeH2Equiv_symm_apply [Fintype ι] (a : {q : ι × ι // q.1 < q.2} → M) :
    (padicLatticeH2Equiv ht).symm a = latticeH2Section ht a :=
  (padicLatticeH2Equiv ht).symm_apply_eq.mpr (latticeH2Eval_section ht a).symm

end TauCeti.ContCohomology
