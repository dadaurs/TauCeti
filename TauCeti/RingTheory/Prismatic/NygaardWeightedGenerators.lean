/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTensorGenerators

/-!
# Weighted generators of a tensor filtration

A weight-`w` generator contributes in degree `n ≥ w` after multiplication
by the coefficient `e ^ (n - w)`. Balancing that coefficient across the
tensor product gives one generator per pair of total weight at most `n`,
independently of the splitting of `n`.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard

variable {R A B D ι κ : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  [Algebra R A] [Algebra R B] [Algebra R D]

/-- Raise all generators of weight at most `n` to degree `n`. -/
@[expose] def weighted (e : R) (w : ι → ℕ) (u : ι → A) (n : ℕ)
    (a : {a // w a ≤ n}) : A := e ^ (n - w a) • u a

/-- External sum of weights. -/
@[expose] def weightSum (w : ι → ℕ) (t : κ → ℕ) (z : ι × κ) : ℕ := w z.1 + t z.2

variable (F : AlgFiltration A) (G : AlgFiltration B) (g : A ⊗[R] B →ₐ[R] D)
  {s e : R} (w : ι → ℕ) (t : κ → ℕ) (u : ι → A) (v : κ → B)

/-- Products of the generators, before raising their degrees. -/
@[expose] def tensorFamily (z : ι × κ) : D := g (u z.1 ⊗ₜ[R] v z.2)

theorem weighted_mem (he : algebraMap R A e ∈ F.ideal 1)
    (hu : ∀ a, u a ∈ F.ideal (w a)) (n : ℕ) (a : {a // w a ≤ n}) :
    weighted e w u n a ∈ F.ideal n := by
  rw [weighted, Algebra.smul_def, map_pow]
  have hpow := F.ideal_pow_le 1 (n - w a) (Ideal.pow_mem_pow he (n - w a))
  simpa only [mul_one, Nat.sub_add_cancel a.property] using F.mul_mem hpow (hu a)

theorem weighted_pure (e : R) {i j n : ℕ} (hij : i + j = n)
    (a : {a // w a ≤ i}) (b : {b // t b ≤ j}) :
    g (weighted e w u i a ⊗ₜ[R] weighted e t v j b) =
      weighted e (weightSum w t) (tensorFamily g u v) n
        ⟨(a.val, b.val), hij ▸ Nat.add_le_add a.property b.property⟩ := by
  simp only [weighted, tensorFamily, weightSum, TensorProduct.smul_tmul_smul, map_smul,
    ← pow_add]
  rw [show i - w a + (j - t b) = n - (w a + t b) by
    have := a.property
    have := b.property
    omega]

theorem weighted_tensor_mem (he : algebraMap R A e ∈ F.ideal 1)
    (hu : ∀ a, u a ∈ F.ideal (w a)) (hv : ∀ b, v b ∈ G.ideal (t b)) (n : ℕ)
    (z : {z // weightSum w t z ≤ n}) :
    weighted e (weightSum w t) (tensorFamily g u v) n z ∈ tensorIdeal F G g n := by
  obtain ⟨⟨a, b⟩, hz⟩ := z
  change w a + t b ≤ n at hz
  let i := n - t b
  have ha : w a ≤ i := by unfold i; omega
  have hij : i + t b = n := by unfold i; omega
  have hp := weighted_pure g w t u v e hij ⟨a, ha⟩ ⟨b, le_rfl⟩
  rw [← hp]
  apply pure_mem_tensorIdeal F G g hij.ge (weighted_mem F w u he hu i _)
  simpa [weighted] using hv b

/-- Weighted generators propagate through extended tensor product along
a map with dense image modulo the two parameters. -/
theorem weighted_tensor_span (he : algebraMap R A e ∈ F.ideal 1)
    (hd : ∀ y : D, ∃ x, y - g x ∈ span {algebraMap R D s} ⊔ span {algebraMap R D e})
    (hu : ∀ a, u a ∈ F.ideal (w a))
    (hsu : ∀ i, SpansStep R F (algebraMap R A s) i (weighted e w u i))
    (hsv : ∀ j, SpansStep R G (algebraMap R B s) j (weighted e t v j)) (n : ℕ) :
    (tensorIdeal F G g n).restrictScalars R ≤
      Submodule.span R (Set.range (weighted e (weightSum w t) (tensorFamily g u v) n)) ⊔
        (stepError (tensorIdeal F G g) (algebraMap R D s) n).restrictScalars R := by
  refine tensorIdeal_test F G g he hd _ _ hsu hsv (weighted_mem F w u he hu) n _
    le_sup_right ?_
  intro i j hij a b
  exact Submodule.mem_sup_left (Submodule.subset_span
    ⟨_, (weighted_pure g w t u v e hij a b).symm⟩)

end TauCeti.Prismatic.Nygaard
