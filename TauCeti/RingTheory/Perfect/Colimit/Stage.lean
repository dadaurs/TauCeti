/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.Colimit

/-!
# Stages and kernels of the colimit perfection

Let `p` be a prime and `A` a commutative ring with `p = 0`. The colimit perfection of `A` is the
direct limit of copies of `A` along the `p`-th power map. This file moves finitely many elements of
it to one common copy of `A`, and computes the kernels of the maps from the copies of `A` and of
the maps that ring homomorphisms induce on colimit perfections.

## Main results

* `TauCeti.ColimitPerfection.mk_eq_mk_of_le`: the class of `x` in one copy of `A` as a class in a
  later copy.
* `TauCeti.ColimitPerfection.exists_forall_eq_mk`: finitely many elements of the colimit perfection
  come from one copy of the ring, and from every later one.
* `TauCeti.ColimitPerfection.ker_mk`, `TauCeti.ColimitPerfection.ker_of`: the kernels of
  `mk A p hA n` and of `of A p hA` are the nilradical of `A`.
* `TauCeti.ColimitPerfection.mk_mem_ker_map_iff`: the class of `x` is in the kernel of the map
  induced by `g` exactly when some `x ^ p ^ k` is in the kernel of `g`.
* `TauCeti.ColimitPerfection.ker_map_le_ker_map`: the kernel of the map induced by `g` is monotone
  in the kernel of `g`.
-/

public section

namespace TauCeti.ColimitPerfection

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] {hA : (p : A) = 0}

/-- The class of `x` in the `n`-th copy of `A` is the class of `x ^ p ^ (m - n)` in the `m`-th
copy, for `n ≤ m`. -/
theorem mk_eq_mk_of_le {n m : ℕ} (h : n ≤ m) (x : A) :
    mk A p hA n x = mk A p hA m (x ^ p ^ (m - n)) := by
  have key := mk_add_apply_pow_pow (hA := hA) n (m - n) x
  rw [Nat.add_sub_cancel' h] at key
  exact key.symm

/-- Finitely many elements of the colimit perfection come from one copy of `A`, and then from
every later copy. -/
theorem exists_forall_eq_mk {ι : Type*} [Finite ι] (z : ι → ColimitPerfection A p hA) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ x : ι → A, ∀ i, z i = mk A p hA n (x i) := by
  choose m y hy using fun i ↦ exists_eq_mk (z i)
  obtain ⟨N, hN⟩ := Set.finite_range m |>.bddAbove
  refine ⟨N, fun n hn ↦ ⟨fun i ↦ y i ^ p ^ (n - m i), fun i ↦ ?_⟩⟩
  rw [hy i]
  exact mk_eq_mk_of_le ((hN ⟨i, rfl⟩).trans hn) (y i)

variable (hA) in
/-- The class of `x` in the `n`-th copy of `A` vanishes in the colimit perfection exactly when `x`
is nilpotent. -/
@[simp]
theorem ker_mk (n : ℕ) : RingHom.ker (mk A p hA n) = nilradical A := by
  ext x
  rw [RingHom.mem_ker, mk_eq_zero_iff, ← mem_pNilradical, pNilradical_prime hp.out]

variable (hA) in
/-- The kernel of the canonical map from `A` to its colimit perfection is the nilradical of
`A`. -/
@[simp]
theorem ker_of : RingHom.ker (of A p hA) = nilradical A := by
  rw [← mk_zero_eq_of, ker_mk]

variable {B C : Type*} [CommRing B] [CommRing C]

/-- The class of `x` in the `n`-th copy of `A` is in the kernel of the map of colimit perfections
induced by `g` exactly when some power `x ^ p ^ k` is in the kernel of `g`. -/
theorem mk_mem_ker_map_iff {hB : (p : B) = 0} {g : A →+* B} {n : ℕ} {x : A} :
    mk A p hA n x ∈ RingHom.ker (map hA hB g) ↔ ∃ k : ℕ, x ^ p ^ k ∈ RingHom.ker g := by
  simp only [RingHom.mem_ker, map_mk, mk_eq_zero_iff, map_pow]

/-- The kernel of the map of colimit perfections induced by `g` is monotone in the kernel of
`g`. -/
theorem ker_map_le_ker_map {hB : (p : B) = 0} {hC : (p : C) = 0} {g₁ : A →+* B} {g₂ : A →+* C}
    (h : RingHom.ker g₁ ≤ RingHom.ker g₂) :
    RingHom.ker (map hA hB g₁) ≤ RingHom.ker (map hA hC g₂) := by
  intro z hz
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  exact mk_mem_ker_map_iff.mpr ((mk_mem_ker_map_iff.mp hz).imp fun _ hk ↦ h hk)

end TauCeti.ColimitPerfection
