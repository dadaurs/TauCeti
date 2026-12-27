/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.QuotientTower

/-!
# Symmetry of cocycles on finite p-adic lattices

The commutator of a continuous two-cocycle for a trivial action is additive
in each variable. Hence symmetry can be checked on coordinate generators.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]

local notation "G" => ι → ℤ_[p]

omit [IsTopologicalAddGroup M] in
theorem eq_zero_of_add_of_single (f : (G) → M) (hf : Continuous f)
    (ha : ∀ x y, f (x + y) = f x + f y) (he : ∀ i, f (Pi.single i 1) = 0) (x : G) :
    f x = 0 := by
  let := Fintype.ofFinite ι
  let F : (G) →+ M := AddMonoidHom.mk' f ha
  have hi (i : ι) : (fun t : ℤ_[p] ↦ F (t • Pi.single i 1)) = fun _ ↦ 0 := by
    refine denseRange_natCast.equalizer (hf.comp (continuous_id.smul continuous_const))
      continuous_const ?_
    funext n
    change F ((n : ℤ_[p]) • Pi.single i 1) = 0
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, show F (Pi.single i 1) = 0 from he i, smul_zero]
  have h : x = ∑ i, x i • Pi.single i (1 : ℤ_[p]) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change F x = 0
  rw [h, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ congrFun (hi i) _

theorem cocycle_symmetric_of_single (z : (G) → (G) → M)
    (hz : Continuous (Function.uncurry z))
    (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t))
    (he : ∀ i j, z (Pi.single i 1) (Pi.single j 1) = z (Pi.single j 1) (Pi.single i 1))
    (x y : G) : z x y = z y x := by
  have ha (t x y : G) :
      z (x + y) t - z t (x + y) = (z x t - z t x) + (z y t - z t y) := by
    rw [show z (x + y) t = z y t + z x (y + t) - z x y by
      rw [← hc, add_sub_cancel_left], show z t (x + y) = z t x + z (t + x) y - z x y by
      rw [hc, add_sub_cancel_left], add_comm y t, add_comm t x,
      show z x (t + y) = z x t + z (x + t) y - z t y by rw [hc, add_sub_cancel_left]]
    abel
  have hcont (t : G) : Continuous fun x ↦ z x t - z t x :=
    (hz.comp (continuous_id.prodMk continuous_const)).sub
      (hz.comp (continuous_const.prodMk continuous_id))
  apply sub_eq_zero.mp
  refine eq_zero_of_add_of_single _ (hcont y) (ha y) ?_ x
  intro i
  apply sub_eq_zero.mpr
  symm
  exact sub_eq_zero.mp (eq_zero_of_add_of_single _ (hcont (Pi.single i 1))
    (ha _) (fun j ↦ sub_eq_zero.mpr (he j i)) y)

end PadicInt
