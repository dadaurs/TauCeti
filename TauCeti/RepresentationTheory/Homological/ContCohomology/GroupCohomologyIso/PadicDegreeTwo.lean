/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicCompletion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.PadicRestriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.IntegerLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.PadicLattice

/-!
# Restriction to the integer lattice in degree two

The explicit restriction map is injective for compact totally disconnected
coefficients. For trivial action on a p-adic module this map is bijective,
since it preserves all alternating coefficients on coordinate vectors.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Finite ι]

/-- The dense lattice homomorphism, bundled for continuous cohomology. -/
def padicLatticeInclusion (p : ℕ) [Fact p.Prime] (ι : Type*) [Finite ι] :
    Multiplicative (ι → ℤ) →ₜ* Multiplicative (ι → ℤ_[p]) :=
  ⟨padicLatticeCast p ι, continuous_of_discreteTopology⟩

theorem padicLatticeInclusion_apply (g : Multiplicative (ι → ℤ)) :
    padicLatticeInclusion p ι g = padicLatticeCast p ι g := (rfl)

@[simp]
theorem padicLatticeInclusion_single [DecidableEq ι] (i : ι) :
    padicLatticeInclusion p ι (ofAdd (Pi.single i 1)) = ofAdd (Pi.single i 1) := by
  apply toAdd.injective
  funext j
  change (padicLatticeCast p ι (ofAdd (Pi.single i 1))).toAdd j = _
  simp [Pi.single_apply]

variable {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [DistribMulAction (Multiplicative (ι → ℤ)) M]
  [ContinuousSMul (Multiplicative (ι → ℤ)) M]
  (ha : ∀ (g : Multiplicative (ι → ℤ)) (m : M), padicLatticeInclusion p ι g • m = g • m)

/-- Restrict continuous degree two to the integer lattice with its discrete topology. -/
def padicLatticeMap2 :
    H2 (Multiplicative (ι → ℤ_[p])) M →+ H2 (Multiplicative (ι → ℤ)) M :=
  explicitMap2 _ M _ M (padicLatticeInclusion p ι) (AddMonoidHom.id M) continuous_id ha

omit [CompactSpace M] [TotallyDisconnectedSpace M] [T2Space M] in
theorem padicLatticeMap2_mk (z : Z2 (Multiplicative (ι → ℤ_[p])) M) :
    padicLatticeMap2 ha z = (cocyclesMap2 _ M _ M (padicLatticeInclusion p ι)
      (AddMonoidHom.id M) continuous_id ha z : H2 (Multiplicative (ι → ℤ)) M) :=
  explicitMap2_mk _ _ _ _ _ _ _ _ _

theorem padicLatticeMap2_injective : Function.Injective (padicLatticeMap2 ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [padicLatticeMap2_mk, H2pi_eq_zero_iff, mem_B2_iff',
      padicLattice_H2pi_eq_zero_iff (padicLatticeCast p ι) (denseRange_padicLatticeCast p ι)]
    rintro ⟨c, -, hc⟩
    refine ⟨c, fun g h ↦ ?_⟩
    have e := hc g h
    rw [cocyclesMap2_apply, ← ha] at e
    exact e

variable [LinearOrder ι]
  (ht : ∀ (g : Multiplicative (ι → ℤ_[p])) (m : M), g • m = m)

omit [CompactSpace M] [TotallyDisconnectedSpace M] [T2Space M] in
theorem latticeH2Eval_padicLatticeMap2 (x : H2 (Multiplicative (ι → ℤ_[p])) M) :
    latticeH2Eval (fun g m ↦ (ha g m).symm.trans (ht _ m)) (padicLatticeMap2 ha x) =
      latticeH2Eval ht x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    ext q
    rw [padicLatticeMap2, explicitMap2_mk, latticeH2Eval_mk, latticeH2Eval_mk]
    simp only [cocyclesMap2_apply, padicLatticeInclusion_single, AddMonoidHom.id_apply]

variable [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

include ht in
theorem padicLatticeMap2_surjective : Function.Surjective (padicLatticeMap2 ha) := by
  intro y
  let h := fun g m ↦ (ha g m).symm.trans (ht _ m)
  refine ⟨(padicLatticeH2Equiv ht).symm (latticeH2Eval h y), intLatticeH2Eval_injective h ?_⟩
  rw [latticeH2Eval_padicLatticeMap2 ha ht, ← padicLatticeH2Equiv_apply,
    AddEquiv.apply_symm_apply]

variable {k : Type u} [CommRing k] {A : Rep k (Multiplicative (ι → ℤ))}
  (e : M ≃+ A) (he : ∀ (g : Multiplicative (ι → ℤ)) m, e (g • m) = A.ρ g (e m))

/-- Comparison with ordinary group cohomology via restriction of continuous classes. -/
def padicLatticeH2Restriction :
    H2 (Multiplicative (ι → ℤ_[p])) M ≃+ groupCohomology A 2 :=
  (AddEquiv.ofBijective (padicLatticeMap2 ha) ⟨padicLatticeMap2_injective ha,
    padicLatticeMap2_surjective ha ht⟩).trans
      (explicitH2AddEquivGroupCohomology (MulEquiv.refl _) e he)

theorem padicLatticeH2Restriction_mk (z : Z2 (Multiplicative (ι → ℤ_[p])) M)
    (c : groupCohomology.cocycles₂ A)
    (hc : ∀ q, c q = e (z.val (padicLatticeCast p ι q.1, padicLatticeCast p ι q.2))) :
    padicLatticeH2Restriction ha ht e he z = groupCohomology.H2π A c := by
  change explicitH2AddEquivGroupCohomology (MulEquiv.refl _) e he
    (padicLatticeMap2 ha z) = _
  rw [padicLatticeMap2, explicitMap2_mk]
  refine explicitH2AddEquivGroupCohomology_mk _ _ _ _ c fun q ↦ ?_
  rw [cocyclesMap2_apply]
  exact hc q

end TauCeti.ContCohomology
