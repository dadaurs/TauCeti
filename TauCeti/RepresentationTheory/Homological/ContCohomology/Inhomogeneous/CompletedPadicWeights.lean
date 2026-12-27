/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.AdicSumAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicWeightDecalage

/-!
# The completed sum of rank-one torus weights

Over a complete adic domain the prime-power characters define a diagonal action on
the completed direct sum of copies of the ring. For nonzero weights the continuous
cohomology of this representation has the uniform cyclotomic annihilator.
-/

public section

namespace TopRep

open CategoryTheory ComplexShape CochainComplex

variable {p : ℕ} [Fact p.Prime] {ι J : Type} [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {d : J → ℕ} {ζ : J → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ d j)) (w : ∀ j, ι → ZMod (p ^ d j))

/-- The completed diagonal representation on rank-one weight spaces. -/
noncomputable abbrev completedPadicWeights (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ d j)) (w : ∀ j, ι → ZMod (p ^ d j)) :=
  adicSum (Ideal.span {(p : R)}) hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

omit [Fact p.Prime] [IsTopologicalRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] in
include hR in
private theorem ring_topology : t = (Ideal.span {(p : R)}).adicModuleTopology R := by
  refine hR.trans ?_
  simpa using (Ideal.span {(p : R)}).adicTopology_map_algebraMap (S := R)

/-- The explicit completed character action is jointly continuous. -/
theorem continuous_completedPadicWeights :
    Continuous fun q : Multiplicative (ι → ℤ_[p]) × (completedPadicWeights hR hζ w).V ↦
      (completedPadicWeights hR hζ w).ρ q.1 q.2 :=
  continuous_adicSum hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
    (fun _ ↦ ring_topology hR) (fun j ↦ continuous_padicWeight R _ (w j))

variable [IsDomain R] [CharZero R] [T2Space R]

/-- The prime-order cyclotomic difference kills every class of the completed sum
as soon as each weight is nonzero. -/
theorem completedPadicWeights_annihilated {ξ : R} (hξ : IsPrimitiveRoot ξ p)
    (hw : ∀ j, w j ≠ 0) (i : ℕ) (x : continuousCohomology i (completedPadicWeights hR hζ w)) :
    (ξ - 1) • x = 0 := by
  have hr : IsSMulRegular R (p : R) := mul_right_injective₀ (Nat.cast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero)
  exact padicWeights_annihilated hξ hζ w hw
    (isAdicSum_adicSumπ hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
      (fun _ ↦ ring_topology hR)) (fun _ ↦ hr) i x

omit [T2Space R] in
/-- The cyclotomic difference acts regularly on the completed coefficient module. -/
theorem completedPadicWeights_regular {ξ : R} (hξ : IsPrimitiveRoot ξ p) :
    IsSMulRegular (completedPadicWeights hR hζ w).V (ξ - 1) := by
  have hr : IsSMulRegular R (p : R) := mul_right_injective₀ (Nat.cast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero)
  exact (isAdicSum_adicSumπ hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
    (fun _ ↦ ring_topology hR)).regular_of_dvd_pow (fun _ ↦ hr) (e := 1)
      (by rw [pow_one]; exact hξ.sub_one_dvd_natCast (Fact.out : p.Prime).one_lt)

/-- The décalage of the continuous cochains of the completed nonintegral weight
representation is acyclic. -/
theorem acyclic_completedPadicWeights {ξ : R} (hξ : IsPrimitiveRoot ξ p)
    (hw : ∀ j, w j ≠ 0) :
    (principalDecalage ((continuousInhomogeneousCochains (completedPadicWeights hR hζ w)
      (continuous_completedPadicWeights hR hζ w)).extend embeddingUpNat) (ξ - 1)
        (regular_continuousCochains_extend (continuous_completedPadicWeights hR hζ w)
          (completedPadicWeights_regular hR hζ w hξ))).Acyclic :=
  (acyclic_decalage_continuousCochains_iff (continuous_completedPadicWeights hR hζ w)
    (completedPadicWeights_regular hR hζ w hξ)).mpr
      (completedPadicWeights_annihilated hR hζ w hξ hw)

end TopRep
