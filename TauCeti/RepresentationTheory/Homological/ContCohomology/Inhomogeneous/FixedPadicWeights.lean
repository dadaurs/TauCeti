/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegralPadicWeights

/-!
# Fixed vectors of completed character sums

Over a domain the completed sum of nontrivial weights has no nonzero fixed vector.
The projection to the zero weights thus splits off exactly the invariants.
-/

public section

namespace TopRep

open CategoryTheory DirectSum

variable {p : ℕ} [Fact p.Prime] {ι J : Type} [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {d : J → ℕ} {ζ : J → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ d j)) (w : ∀ j, ι → ZMod (p ^ d j))
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R]

/-- A completed sum of nontrivial weights has zero invariants. -/
theorem completedPadicWeights_fixed_eq_zero (hw : ∀ j, w j ≠ 0)
    (x : (completedPadicWeights hR hζ w).V)
    (hx : ∀ g, (completedPadicWeights hR hζ w).ρ g x = x) : x = 0 := by
  let Y := fun j ↦ padicWeight R (hζ j).pow_eq_one (w j)
  apply adicCoord_ext (Ideal.span {(p : R)}) (fun j ↦ (Y j).V)
  intro j
  refine Eq.trans ?_ (map_zero (adicCoord (Ideal.span {(p : R)}) (fun i ↦ (Y i).V) j)).symm
  obtain ⟨g, r, m, _, hr, _, hn⟩ := padicWeight_nontrivial R (hζ j) (hw j)
  let z : R := adicCoord (Ideal.span {(p : R)}) (fun j ↦ (Y j).V) j x
  change z = (0 : R)
  by_contra hz
  apply hn
  apply mul_right_cancel₀ hz
  rw [one_mul]
  exact (hr z).symm.trans ((adicCoord_action _ hR Y g x j).symm.trans
    (congrArg (adicCoord _ (fun i ↦ (Y i).V) j) (hx g)))

variable [DecidableEq J]

/-- Projecting and reinserting the integral part fixes every invariant vector. -/
theorem integralPadicWeights_retract_fixed (x : (completedPadicWeights hR hζ w).V)
    (hx : ∀ g, (completedPadicWeights hR hζ w).ρ g x = x) :
    (adicSubsumInclusion _ hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
      (fun j ↦ w j = 0)).hom
        ((adicSubsumProjection _ hR (fun j ↦ padicWeight R (hζ j).pow_eq_one (w j))
          (fun j ↦ w j = 0)).hom x) = x := by
  let Y := fun j ↦ padicWeight R (hζ j).pow_eq_one (w j)
  let s := adicSubsumProjection _ hR Y (fun j ↦ w j ≠ 0)
  have hs : s.hom x = 0 := by
    apply completedPadicWeights_fixed_eq_zero hR (fun j : {j // w j ≠ 0} ↦ hζ j)
      (fun j ↦ w j) (fun j ↦ j.property)
    intro g
    exact (s.hom.isIntertwining g x).symm.trans (congrArg s.hom (hx g))
  have h := adicSubsum_decomposition _ hR Y (fun j ↦ w j = 0) x
  unfold s at hs
  rw [hs, map_zero, add_zero] at h
  exact h

end TopRep
