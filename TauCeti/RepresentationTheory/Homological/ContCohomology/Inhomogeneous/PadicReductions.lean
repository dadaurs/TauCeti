/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.DiscreteReductions
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.OrdinaryCohomology

/-!
# Lattice comparison from discrete p-primary reductions

A closed embedding of coefficient groups suffices. The coordinates need not
be equivariant, provided the original action is jointly continuous. The
restriction is computed on the original topological representation.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Topology TauCeti.ContCohomology

universe u

variable {k ι : Type u} [CommRing k] [TopologicalSpace k] [Finite ι]
  {p : ℕ} [Fact p.Prime]
  (X : TopRep.{u} k (Multiplicative (ι → ℤ_[p])))
  {I : Type*} {N : I → Type*} [∀ i, AddCommGroup (N i)]
  [∀ i, TopologicalSpace (N i)] [∀ i, DiscreteTopology (N i)]
  (q : X.V →+ ∀ i, N i) (hq : IsClosedEmbedding q)
  (hp : ∀ i (x : N i), ∃ n : ℕ, p ^ n • x = 0)
  (A : Rep k (Multiplicative (ι → ℤ))) (e : X.V ≃ₗ[k] A)
  (he : ∀ g m, e (X.ρ (padicLatticeCast p ι g) m) = A.ρ g (e m))
  (hX : Continuous fun t : Multiplicative (ι → ℤ_[p]) × X.V ↦ X.ρ t.1 t.2)

local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "φ" => padicLatticeCast p ι

include hq hp in
theorem quasiIsoAt_toOrdinaryCochains_of_reductions (n : ℕ) (hn : n ≤ 2) :
    QuasiIsoAt (toOrdinaryCochains X A φ e.toLinearMap he hX) n := by
  have : T2Space X.V := hq.isEmbedding.t2Space
  have : TotallyDisconnectedSpace X.V := hq.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let act : DistribMulAction Γ X.V :=
    { smul := fun g x ↦ X.ρ g x
      one_smul := fun x ↦ DFunLike.congr_fun (map_one X.ρ) x
      mul_smul := fun g h x ↦ DFunLike.congr_fun (map_mul X.ρ g h) x
      smul_add := fun g ↦ map_add (X.ρ g)
      smul_zero := fun g ↦ map_zero (X.ρ g) }
  have : ContinuousSMul Γ X.V := ⟨hX⟩
  have : SMulCommClass Γ k X.V := ⟨fun g t x ↦ map_smul (X.ρ g) t x⟩
  exact ordinaryRestriction_quasiIsoAt_of_le_two
    (hasCompactProPCover_of_reductions q hq hp Γ) e he n hn

include hq hp in
theorem isIso_toOrdinaryCohomology_of_reductions (n : ℕ) (hn : n ≤ 2) :
    IsIso (toOrdinaryCohomology X A φ e.toLinearMap he hX n) :=
  (isIso_toOrdinaryCohomology_iff X A φ e.toLinearMap he hX n).mpr
    (quasiIsoAt_toOrdinaryCochains_of_reductions X q hq hp A e he hX n hn)

end TopRep
