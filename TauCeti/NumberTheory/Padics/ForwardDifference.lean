/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.ForwardDifference
public import TauCeti.NumberTheory.Padics.QuotientTower
public import TauCeti.Topology.CompactOpen
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Forward differences with discrete p-primary coefficients

The period sum of any locally constant function on the p-adic integers
is annihilated by some power of p. Lifting to the corresponding longer
cycle gives a continuous primitive. Compactness of the p-adic integers
allows the choice of primitives to vary continuously with a parameter.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] (hp : ∀ m : M, ∃ e : ℕ, p ^ e • m = 0)

include hp in
theorem exists_forward_difference (f : C(ℤ_[p], M)) :
    ∃ F : C(ℤ_[p], M), ∀ x, F (x + 1) - F x = f x := by
  obtain ⟨n, g, hg⟩ :=
    ((IsLocallyConstant.iff_continuous _).mpr f.continuous).exists_comp_toZModPow_eq
  obtain ⟨e, he⟩ := hp (∑ i ∈ Finset.range (p ^ n), g i)
  have hne : n ≤ n + e := Nat.le_add_right _ _
  have H (N : ℕ) (hN : N = p ^ n * p ^ e) (h : p ^ n ∣ N) :
      ∃ F : ZMod N → M, ∀ x, F (x + 1) - F x = g (ZMod.castHom h _ x) := by
    subst N
    exact ZMod.exists_forward_difference_cast g he
  obtain ⟨F, hF⟩ := H _ (pow_add p n e) (pow_dvd_pow p hne)
  refine ⟨⟨F ∘ toZModPow (n + e),
    continuous_of_discreteTopology.comp (continuous_toZModPow _)⟩, fun x ↦ ?_⟩
  simp only [ContinuousMap.coe_mk, Function.comp_apply, map_add, map_one, hF]
  rw [← RingHom.comp_apply, zmod_cast_comp_toZModPow _ _ hne]
  exact congrFun hg x

include hp in
theorem exists_forward_difference_family {T : Type*} [TopologicalSpace T]
    (f : C(T × ℤ_[p], M)) :
    ∃ F : C(T × ℤ_[p], M), ∀ t x, F (t, x + 1) - F (t, x) = f (t, x) := by
  choose S hS using exists_forward_difference hp
  let g : C(T, C(ℤ_[p], M)) :=
    ⟨S ∘ f.curry, continuous_of_discreteTopology.comp f.curry.continuous⟩
  exact ⟨g.uncurry, fun t x ↦ hS (f.curry t) x⟩

end PadicInt
