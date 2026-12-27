/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicSum

/-!
# Integrating a continuous two-cocycle on the p-adic integers

Summation in the first variable solves the difference equation along the
generator one. The cocycle identity propagates the equation to every second
argument, by density. No normalization at zero is required.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [T2Space M]

/-- A solution of the first-difference equation for a two-cocycle is a
primitive after subtracting the constant term of the cocycle. -/
theorem primitive_of_succ (z : ℤ_[p] → ℤ_[p] → M)
    (hz : Continuous (Function.uncurry z))
    (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t))
    (F : ℤ_[p] → M) (hF : Continuous F) (h0 : F 0 = 0)
    (hs : ∀ x, F (x + 1) = F x + z x 1) (x y : ℤ_[p]) :
    F (x + y) - z 0 0 = (F x - z 0 0) + (F y - z 0 0) + z x y := by
  have hzx : Continuous (z x) := hz.comp (continuous_const.prodMk continuous_id)
  refine congrFun (denseRange_natCast.equalizer
    (show Continuous fun t ↦ F (x + t) - z 0 0 from
      (hF.comp (continuous_const.add continuous_id)).sub continuous_const)
    ((continuous_const.add (hF.sub continuous_const)).add hzx) ?_) y
  funext n
  change F (x + (n : ℤ_[p])) - z 0 0 =
    (F x - z 0 0) + (F n - z 0 0) + z x n
  induction n with
  | zero =>
    have e : z x 0 = z 0 0 := add_right_cancel (by simpa only [add_zero] using hc x 0 0)
    rw [Nat.cast_zero, add_zero, h0, e]
    abel
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, hs, hs, add_sub_right_comm, ih,
      add_assoc _ (z x n), hc]
    abel

variable {R : Type*} [CommRing R] [Module R M] {I : Ideal R} [IsAdicComplete I M]

/-- Continuous two-cocycles for the trivial action on complete adic modules
are coboundaries on the p-adic integers. -/
theorem exists_continuous_primitive_adic
    (hM : ‹TopologicalSpace M› = I.adicModuleTopology M) (hI : I.FG) (hp : (p : R) ∈ I)
    (z : ℤ_[p] → ℤ_[p] → M) (hz : Continuous (Function.uncurry z))
    (hc : ∀ x y t, z x y + z (x + y) t = z y t + z x (y + t)) :
    ∃ b : ℤ_[p] → M, Continuous b ∧ ∀ x y, b (x + y) = b x + b y + z x y := by
  have h : Continuous fun x ↦ z x 1 := hz.comp (continuous_id.prodMk continuous_const)
  obtain ⟨F, hF, hs⟩ := exists_continuous_sum_adic hM hI hp _ h
  exact ⟨fun x ↦ F x - z 0 0, hF.sub continuous_const,
    primitive_of_succ z hz hc F hF (by simpa using hs 0) (continuous_sum_succ h hF hs)⟩

end PadicInt
