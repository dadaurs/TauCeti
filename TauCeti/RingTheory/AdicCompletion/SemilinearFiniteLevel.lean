/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.SemilinearBijective

/-!
# Semilinear completion and its finite levels

Levelwise bijectivity implies bijectivity on completions for any pair
of compatible ideals. The converse holds for extended ideals.
-/

public noncomputable section

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {I : Ideal R} {J : Ideal S} {σ : R →+* S} (h : I.map σ ≤ J) (f : M →ₛₗ[σ] N)

/-- The inverse on the limit is assembled from unique preimages at each order. -/
theorem mapSemilinear_bijective_of_reduceAtPower
    (hf : ∀ n, Function.Bijective (f.reduceAtPower h n)) :
    Function.Bijective (mapSemilinear h f) := by
  constructor
  · intro x y he
    apply ext
    intro n
    exact (hf n).1 (congrArg (fun z ↦ z.val n) he)
  · intro y
    choose x hx using fun n ↦ (hf n).2 (y.val n)
    have hc {m n : ℕ} (hmn : m ≤ n) : transitionMap I M hmn (x n) = x m := by
      apply (hf m).1
      rw [← f.transitionMap_reduceAtPower h n hmn, hx, hx, transitionMap_comp_eval_apply]
    exact ⟨⟨x, fun hmn ↦ hc hmn⟩, ext hx⟩

/-- Surjectivity descends to every order without hypotheses on the ideals. -/
theorem surjective_reduceAtPower_of_mapSemilinear
    (hf : Function.Surjective (mapSemilinear h f)) (n : ℕ) :
    Function.Surjective (f.reduceAtPower h n) := by
  intro y
  obtain ⟨z, rfl⟩ := eval_surjective J N n y
  obtain ⟨x, rfl⟩ := hf z
  exact ⟨x.val n, rfl⟩

/-- For extended ideals, the semilinear completion detects levelwise bijectivity. -/
theorem mapSemilinear_bijective_iff_reduceAtPower (he : I.map σ = J) :
    Function.Bijective (mapSemilinear he.le f) ↔
      ∀ n, Function.Bijective (f.reduceAtPower he.le n) := by
  refine ⟨fun hf n ↦ ⟨?_, surjective_reduceAtPower_of_mapSemilinear he.le f hf.2 n⟩,
    mapSemilinear_bijective_of_reduceAtPower he.le f⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.reduceAtPower_mk, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  exact ((mapSemilinear_bijective_iff he f).mp hf).2 n hx

end AdicCompletion
