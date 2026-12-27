/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.CompletedLaurentAction
public import TauCeti.RingTheory.AdicCompletion.FilteredLinearMap

/-!
# Invariant linear maps on the completed Laurent tower

A lattice-invariant linear map to a torsion-free separated module is uniquely
determined by its restriction to the fixed algebra. This criterion does not
require a choice of coordinates on the target module.
-/

public section

namespace PadicInt

open AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  {R : Type*} [CommRing R] [TopologicalSpace R] {ζ : ℕ → R}
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M]

local notation "W" => ι → Localization.Away (p : ℤ)
local notation "A" => AddMonoidAlgebra R (ι → Localization.Away (p : ℤ))
local notation "B" => Ideal.extendedIdealCompletion I A

/-- An invariant linear map kills every monomial with a nontrivial weight. -/
theorem invariantMap_single_eq_zero (hM : ∀ r : R, r ≠ 0 → IsSMulRegular M r)
    (f : B →ₗ[R] M) (hf : ∀ g b, f (completedLaurentAction hζ hc I g b) = f b)
    (x : W) (g : Multiplicative (ι → ℤ_[p])) (hg : laurentWeightCharacter hζ x g ≠ 1)
    (r : R) : f (I.extendedIdealToCompletionₐ A (single x r)) = 0 := by
  apply hM _ (sub_ne_zero.mpr hg)
  change (laurentWeightCharacter hζ x g - 1) • _ = _ • (0 : M)
  rw [smul_zero, sub_smul, one_smul, ← map_smul, ← map_smul, smul_single',
    ← laurentAction_single hζ hc, ← completedLaurentAction_of, hf, sub_self]

/-- Agreement on invariant elements suffices to compare invariant maps. -/
theorem invariantMap_ext (hI : I.FG) [IsHausdorff I M]
    (hM : ∀ r : R, r ≠ 0 → IsSMulRegular M r)
    (f k : B →ₗ[R] M) (hf : ∀ g b, f (completedLaurentAction hζ hc I g b) = f b)
    (hk : ∀ g b, k (completedLaurentAction hζ hc I g b) = k b)
    (h : ∀ b, (∀ g, completedLaurentAction hζ hc I g b = b) → f b = k b) :
    f = k := by
  apply I.extendedIdealCompletion_linearMap_ext hI
  intro a
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single x r =>
    by_cases hx : ∀ g, laurentWeightCharacter hζ x g = 1
    · apply h
      intro g
      rw [completedLaurentAction_of, laurentAction_single, hx, one_mul]
    obtain ⟨g, hg⟩ := not_forall.mp hx
    rw [invariantMap_single_eq_zero hζ hc I hM f hf x g hg,
      invariantMap_single_eq_zero hζ hc I hM k hk x g hg]

end PadicInt
