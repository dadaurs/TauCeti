/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Basic

import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Witt vectors of an exact sequence of integral combinations of ring homomorphisms

Let `f i : R →+* S` and `g j : S →+* T` be finite families of homomorphisms of commutative rings and
let `c i` and `c' j` be integers. The combinations `∑ i, c i • f i` and `∑ j, c' j • g j` are
additive maps `R → S → T`. The differentials of the Čech complex of a sheaf of rings and of the
Amitsur complex of an algebra have this form. Applying Witt vectors to the homomorphisms, and not to
the combinations, gives additive maps `W(R) → W(S) → W(T)`, and the same for the truncated Witt
vectors `W_n`. This file proves that these are exact if `R → S → T` is exact and their composition
is zero (`TruncatedWittVector.exact_sum_zsmul_map` and `WittVector.exact_sum_zsmul_map`). The rings
are arbitrary: `p` need not vanish in them, and they need not be perfect.

The proof uses the exact sequences `0 → R → W_{n+1}(R) → W_n(R) → 0`, whose first map is the
`n`-fold Verschiebung. They are natural in the ring `R`. So a primitive of the truncation to length
`n` of a cocycle lifts to a primitive of its truncation to length `n + 1`. This proves the statement
for `W_n` by induction, and a compatible sequence of primitives gives a primitive in `W(R)`.

The condition on the composition does not follow from exactness of `R → S → T`. Let `R = S = T` be a
nonzero ring in which `p = 0`, let the first family be `p` times the identity and the second one the
identity. Then the sequence `R → R → R` is given by `0` and the identity, which is exact, but the
composition `W(R) → W(R)` is multiplication by `p`.

## Main results

* `TruncatedWittVector.exact_sum_zsmul_map`: exactness for truncated Witt vectors.
* `WittVector.exact_sum_zsmul_map`: exactness for Witt vectors.
* `TruncatedWittVector.exact_map_sum_zsmul_map` and `WittVector.exact_map_sum_zsmul_map`: the case
  in which the first map is a ring homomorphism, for instance an augmentation.
-/

public section

variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → ℤ} {f : ι → R →+* S} {c' : κ → ℤ} {g : κ → S →+* T}

namespace TruncatedWittVector

/-- The kernel of the truncation `W_{n+1}(R) → W_n(R)` is the image of `R` under the `n`-fold
Verschiebung. -/
private theorem exists_iterateVerschiebung_eq_of_truncate_eq_zero {n : ℕ}
    {x : TruncatedWittVector p (1 + n) R} (hx : truncate (Nat.le_add_left n 1) x = 0) :
    ∃ r : R, iterateVerschiebung 1 n ((oneEquiv p R).symm r) = x := by
  obtain ⟨y, rfl⟩ := (ker_truncate_eq_range_iterateVerschiebung 1 n).subset hx
  exact ⟨oneEquiv p R y, by rw [RingEquiv.symm_apply_apply]⟩

/-- An integral combination of the maps of Witt vectors induced by ring homomorphisms commutes with
the `n`-fold Verschiebung `R → W_{n+1}(R)`. -/
private theorem sum_zsmul_map_iterateVerschiebung (c : ι → ℤ) (f : ι → R →+* S) (n : ℕ) (r : R) :
    ∑ i, c i • map (1 + n) (f i) (iterateVerschiebung 1 n ((oneEquiv p R).symm r)) =
      iterateVerschiebung 1 n ((oneEquiv p S).symm (∑ i, c i • f i r)) := by
  have h (i : ι) : map 1 (f i) ((oneEquiv p R).symm r) = (oneEquiv p S).symm (f i r) := by
    rw [RingEquiv.eq_symm_apply, oneEquiv_apply, map_coeff, oneEquiv_symm_apply_coeff]
  simp only [map_iterateVerschiebung, h, map_sum, map_zsmul]

/-- An integral combination of the maps of Witt vectors induced by ring homomorphisms commutes with
truncation. -/
private theorem truncate_sum_zsmul_map (c : ι → ℤ) (f : ι → R →+* S) {m n : ℕ} (h : n ≤ m)
    (x : TruncatedWittVector p m R) :
    truncate h (∑ i, c i • map m (f i) x) = ∑ i, c i • map n (f i) (truncate h x) := by
  simp only [map_sum, map_zsmul, map_truncate]

/-- Let `R → S → T` be exact. Then a primitive of the truncation to length `n` of a cocycle `y` of
length `n + 1` lifts to a primitive of `y`. -/
private theorem exists_truncate_eq_and_sum_zsmul_map_eq
    (h : Function.Exact (fun r ↦ ∑ i, c i • f i r) (fun s ↦ ∑ j, c' j • g j s)) {k n : ℕ}
    (hk : k = 1 + n) (hn : n ≤ k)
    (hd : ∀ x : TruncatedWittVector p k R, ∑ j, c' j • map k (g j) (∑ i, c i • map k (f i) x) = 0)
    {y : TruncatedWittVector p k S} (hy : ∑ j, c' j • map k (g j) y = 0)
    {x : TruncatedWittVector p n R} (hx : ∑ i, c i • map n (f i) x = truncate hn y) :
    ∃ x' : TruncatedWittVector p k R, truncate hn x' = x ∧ ∑ i, c i • map k (f i) x' = y := by
  subst hk
  obtain ⟨x, rfl⟩ := truncate_surjective hn x
  -- The difference of `y` and the image of `x` comes from an element `s` of `S`.
  obtain ⟨s, hs⟩ := exists_iterateVerschiebung_eq_of_truncate_eq_zero
    (x := y - ∑ i, c i • map (1 + n) (f i) x) (by
      rw [map_sub, truncate_sum_zsmul_map, hx, sub_self])
  -- It is a cocycle, because Verschiebung is injective.
  obtain ⟨r, rfl⟩ := (h s).mp <| (oneEquiv p T).symm.injective <|
    iterateVerschiebung_injective 1 n <| by
      rw [← sum_zsmul_map_iterateVerschiebung, hs]
      simp only [map_sub, smul_sub, Finset.sum_sub_distrib, hy, hd, sub_zero, map_zero]
  refine ⟨x + iterateVerschiebung 1 n ((oneEquiv p R).symm r), ?_, ?_⟩
  · rw [map_add, add_eq_left]
    exact (ker_truncate_eq_range_iterateVerschiebung 1 n).superset ⟨_, rfl⟩
  · simp only [map_add, smul_add, Finset.sum_add_distrib]
    rw [sum_zsmul_map_iterateVerschiebung, hs, add_sub_cancel]

/-- Let `R → S → T` be an exact sequence of rings whose maps are integral combinations
`∑ i, c i • f i` and `∑ j, c' j • g j` of ring homomorphisms. Then the sequence
`W_n(R) → W_n(S) → W_n(T)` of the same combinations of the homomorphisms induced by `f i` and `g j`
is exact, provided that it is a complex. -/
theorem exact_sum_zsmul_map
    (h : Function.Exact (fun r ↦ ∑ i, c i • f i r) (fun s ↦ ∑ j, c' j • g j s)) (n : ℕ)
    (hd : ∀ x : TruncatedWittVector p n R,
      ∑ j, c' j • map n (g j) (∑ i, c i • map n (f i) x) = 0) :
    Function.Exact (fun x : TruncatedWittVector p n R ↦ ∑ i, c i • map n (f i) x)
      (fun y ↦ ∑ j, c' j • map n (g j) y) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ hd x⟩
  induction n with
  | zero => exact ⟨0, ext fun i ↦ i.elim0⟩
  | succ n ih =>
    have hd' (x : TruncatedWittVector p n R) :
        ∑ j, c' j • map n (g j) (∑ i, c i • map n (f i) x) = 0 := by
      obtain ⟨x, rfl⟩ := truncate_surjective n.le_succ x
      rw [← truncate_sum_zsmul_map, ← truncate_sum_zsmul_map, hd, map_zero]
    obtain ⟨x, hx⟩ := ih hd' (truncate n.le_succ y)
      ((truncate_sum_zsmul_map ..).symm.trans ((congrArg _ hy).trans (map_zero _)))
    exact (exists_truncate_eq_and_sum_zsmul_map_eq h (n.add_comm 1) n.le_succ hd hy hx).imp
      fun _ ↦ And.right

/-- Let `R → S → T` be an exact sequence of rings whose first map is a ring homomorphism `φ` and
whose second map is an integral combination `∑ j, c' j • g j` of ring homomorphisms. Then the
sequence `W_n(R) → W_n(S) → W_n(T)` is exact, provided that it is a complex. -/
theorem exact_map_sum_zsmul_map {φ : R →+* S}
    (h : Function.Exact φ (fun s ↦ ∑ j, c' j • g j s)) (n : ℕ)
    (hd : ∀ x : TruncatedWittVector p n R, ∑ j, c' j • map n (g j) (map n φ x) = 0) :
    Function.Exact (map (p := p) n φ) (fun y ↦ ∑ j, c' j • map n (g j) y) := by
  simpa using exact_sum_zsmul_map (c := fun _ : Unit ↦ 1) (f := fun _ ↦ φ) (by simpa using h) n
    (by simpa using hd)

end TruncatedWittVector

namespace WittVector

/-- Truncated Witt vectors `u n` of all lengths which are compatible with the truncations are the
truncations of a Witt vector. -/
theorem exists_forall_truncate_eq (u : ∀ n, TruncatedWittVector p n R)
    (hu : ∀ n, TruncatedWittVector.truncate n.le_succ (u (n + 1)) = u n) :
    ∃ x : WittVector p R, ∀ n, truncate n x = u n := by
  have h {m n : ℕ} (hmn : m ≤ n) : TruncatedWittVector.truncate hmn (u n) = u m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih => rw [← ih, ← hu n, TruncatedWittVector.truncate_truncate]
  refine ⟨mk p fun n ↦ (u (n + 1)).coeff (Fin.last n), fun n ↦ TruncatedWittVector.ext fun i ↦ ?_⟩
  rw [coeff_truncate, coeff_mk, ← h (Nat.succ_le_of_lt i.isLt), TruncatedWittVector.coeff_truncate]
  rfl

/-- An integral combination of the maps of Witt vectors induced by ring homomorphisms commutes with
truncation. -/
private theorem truncate_sum_zsmul_map (c : ι → ℤ) (f : ι → R →+* S) (n : ℕ) (x : WittVector p R) :
    truncate n (∑ i, c i • map (f i) x) =
      ∑ i, c i • TruncatedWittVector.map n (f i) (truncate n x) := by
  simp only [map_sum, map_zsmul, TruncatedWittVector.map_wittVector_truncate]

/-- Let `R → S → T` be an exact sequence of rings whose maps are integral combinations
`∑ i, c i • f i` and `∑ j, c' j • g j` of ring homomorphisms. Then the sequence
`W(R) → W(S) → W(T)` of the same combinations of the homomorphisms induced by `f i` and `g j` is
exact, provided that it is a complex. -/
theorem exact_sum_zsmul_map
    (h : Function.Exact (fun r ↦ ∑ i, c i • f i r) (fun s ↦ ∑ j, c' j • g j s))
    (hd : ∀ x : WittVector p R, ∑ j, c' j • map (g j) (∑ i, c i • map (f i) x) = 0) :
    Function.Exact (fun x : WittVector p R ↦ ∑ i, c i • map (f i) x)
      (fun y ↦ ∑ j, c' j • map (g j) y) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ hd x⟩
  have hd' (n : ℕ) (x : TruncatedWittVector p n R) : ∑ j, c' j • TruncatedWittVector.map n (g j)
      (∑ i, c i • TruncatedWittVector.map n (f i) x) = 0 := by
    obtain ⟨x, rfl⟩ := truncate_surjective p n R x
    rw [← truncate_sum_zsmul_map, ← truncate_sum_zsmul_map, hd, map_zero]
  -- A compatible sequence of primitives of the truncations of `y`.
  have step (n : ℕ) (x : {x : TruncatedWittVector p n R //
      ∑ i, c i • TruncatedWittVector.map n (f i) x = truncate n y}) :=
    TruncatedWittVector.exists_truncate_eq_and_sum_zsmul_map_eq h (n.add_comm 1) n.le_succ
      (hd' (n + 1)) (y := truncate (n + 1) y)
      ((truncate_sum_zsmul_map ..).symm.trans ((congrArg _ hy).trans (map_zero _)))
      (x.property.trans (TruncatedWittVector.truncate_wittVector_truncate _ _).symm)
  choose s hs hs' using step
  let u (n : ℕ) : {x : TruncatedWittVector p n R //
      ∑ i, c i • TruncatedWittVector.map n (f i) x = truncate n y} :=
    n.rec ⟨0, TruncatedWittVector.ext fun i ↦ i.elim0⟩ fun n x ↦ ⟨s n x, hs' n x⟩
  obtain ⟨x, hx⟩ := exists_forall_truncate_eq (fun n ↦ (u n).val) fun n ↦ hs n (u n)
  refine ⟨x, sub_eq_zero.mp ?_⟩
  rw [← Ideal.mem_bot, ← TruncatedWittVector.iInf_ker_truncate, Ideal.mem_iInf]
  intro n
  rw [RingHom.mem_ker, map_sub, truncate_sum_zsmul_map, hx, (u n).property, sub_self]

/-- Let `R → S → T` be an exact sequence of rings whose first map is a ring homomorphism `φ` and
whose second map is an integral combination `∑ j, c' j • g j` of ring homomorphisms. Then the
sequence `W(R) → W(S) → W(T)` is exact, provided that it is a complex. -/
theorem exact_map_sum_zsmul_map {φ : R →+* S}
    (h : Function.Exact φ (fun s ↦ ∑ j, c' j • g j s))
    (hd : ∀ x : WittVector p R, ∑ j, c' j • map (g j) (map φ x) = 0) :
    Function.Exact (map (p := p) φ) (fun y ↦ ∑ j, c' j • map (g j) y) := by
  simpa using exact_sum_zsmul_map (c := fun _ : Unit ↦ 1) (f := fun _ ↦ φ) (by simpa using h)
    (by simpa using hd)

end WittVector
