/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Filtered

/-!
# Linear maps out of an algebra completion

An extended-ideal completion has the original algebra as an adically dense
submodule. Consequently linear maps into any separated module are determined
by their values on the original algebra.
-/

public section

namespace Ideal

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  (I : Ideal R)

/-- Approximate an element of the extended-ideal completion to arbitrary precision. -/
theorem extendedIdealCompletion_approx (hI : I.FG) (x : I.extendedIdealCompletion A) (n : ℕ) :
    ∃ a : A, x - I.extendedIdealToCompletionₐ A a ∈
      I ^ n • (⊤ : Submodule R (I.extendedIdealCompletion A)) := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    exact Submodule.mem_top
  | succ k =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (extendedIdealCompletionProjection I k x)
    refine ⟨a, ?_⟩
    rw [pow_smul_top_eq_restrictScalars_map_pow, Submodule.restrictScalars_mem,
      ← ker_extendedIdealCompletionProjection I hI k, RingHom.mem_ker, RingHom.coe_coe,
      map_sub, extendedIdealToCompletionₐ, TauCeti.AlgFiltration.toCompletionₐ_apply,
      extendedIdealCompletionProjection_toCompletion, ha, sub_self]

/-- Extensionality for linear maps to a separated module. -/
theorem extendedIdealCompletion_linearMap_ext (hI : I.FG) [IsHausdorff I M]
    {f g : I.extendedIdealCompletion A →ₗ[R] M}
    (h : ∀ a, f (I.extendedIdealToCompletionₐ A a) = g (I.extendedIdealToCompletionₐ A a)) :
    f = g := by
  apply LinearMap.ext
  intro x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun n ↦ SModEq.zero.mpr ?_
  obtain ⟨a, ha⟩ := I.extendedIdealCompletion_approx hI x n
  have he : (f - g) (x - I.extendedIdealToCompletionₐ A a) = f x - g x := by
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h, sub_self, sub_zero]
  rw [← he]
  exact Submodule.smul_top_le_comap_smul_top (I ^ n) (f - g) ha

end Ideal
