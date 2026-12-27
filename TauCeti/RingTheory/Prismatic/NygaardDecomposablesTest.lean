/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDecomposables

/-!
# Testing indecomposability on homogeneous products

Containment of the decomposable submodule is equivalent to the corresponding
test on products of representatives. This also characterizes the vanishing of
the indecomposable quotient in a single degree.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

variable {B : Type*} [CommRing B] (φ : B →+* B) (J : Ideal B)

local notation "F" => fil φ J

theorem product_mem_decomposableGr {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {a b : B} (ha : a ∈ F i) (hb : b ∈ F j) :
    Submodule.Quotient.mk (⟨a * b, mul_mem_fil ha hb⟩ : F (i + j)) ∈
      decomposableGr φ J (i + j) :=
  (mk_mem_decomposableGr_iff φ J _).mpr
    (fil_mul_le_decomposableFil φ J hi hj (Ideal.mul_mem_mul ha hb))

/-- It suffices to test products of actual representatives of positive degree. -/
theorem decomposableGr_le_iff (n : ℕ) (M : Submodule B (gr φ J n)) :
    decomposableGr φ J n ≤ M ↔
      ∀ i j : ℕ, 0 < i → 0 < j → i + j = n → ∀ a ∈ F i, ∀ b ∈ F j,
        ∀ h : a * b ∈ F n, Submodule.Quotient.mk (⟨a * b, h⟩ : F n) ∈ M := by
  constructor
  · rintro h i j hi hj rfl a ha b hb _
    exact h (product_mem_decomposableGr φ J hi hj ha hb)
  intro h
  let q : F n →ₗ[B] gr φ J n := Submodule.mkQ _
  let K : Ideal B := (M.comap q).map (F n).subtype
  have hk (x : F n) : (x : B) ∈ K ↔ Submodule.Quotient.mk x ∈ M := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact (Subtype.ext he : y = x) ▸ (show Submodule.Quotient.mk y ∈ M from hy)
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hl : decomposableFil φ J n ≤ K := by
    rw [decomposableFil_le_iff]
    constructor
    · intro a ha
      let x : F n := ⟨a, fil_antitone n.le_succ ha⟩
      apply (hk x).mpr
      have hz : (Submodule.Quotient.mk x : gr φ J n) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ha
      rw [hz]
      exact zero_mem _
    · rintro i j hi hj rfl
      refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
      exact (hk ⟨a * b, mul_mem_fil ha hb⟩).mpr (h i j hi hj rfl a ha b hb _)
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (hk y).mp (hl ((mk_mem_decomposableGr_iff φ J y).mp hx))

theorem decomposableGr_eq_top_iff (n : ℕ) :
    decomposableGr φ J n = ⊤ ↔ decomposableFil φ J n = F n := by
  constructor
  · intro h
    refine le_antisymm (decomposableFil_le_fil φ J n) fun x hx ↦ ?_
    apply (mk_mem_decomposableGr_iff φ J ⟨x, hx⟩).mp
    rw [h]
    trivial
  · intro h
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mk_mem_decomposableGr_iff, h]
    exact y.property

/-- Generation by the first step in degree n implies vanishing in that degree. -/
theorem decomposableGr_eq_top_of_eq_pow {n : ℕ} (hn : 2 ≤ n) (h : F n = F 1 ^ n) :
    decomposableGr φ J n = ⊤ := by
  rw [decomposableGr_eq_top_iff]
  exact le_antisymm (decomposableFil_le_fil φ J n) (h ▸ fil_one_pow_le_decomposableFil φ J hn)

end TauCeti.Prismatic.Nygaard
