/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Completion

/-!
# Checking a δ-map on a dense subring

Compatibility with δ defines a subring, even with p-torsion in the target.
It is closed under division by units in the subring. The operation δ loses
at most one power of an ideal containing p, so density in the source and
separation of the target suffice to conclude that the map commutes with δ.
-/

public section

namespace TauCeti.DeltaRing

open Ideal

variable {p : ℕ} [hp : Fact p.Prime] {C D : Type*} [CommRing C] [CommRing D]
  [DeltaRing p C] [DeltaRing p D] (f : C →+* D)

/-- The subring where a given ring map respects δ. -/
def deltaLocus (p : ℕ) [DeltaRing p C] [DeltaRing p D] (f : C →+* D) :
    Subring C where
  carrier := {x | f (delta p x) = delta p (f x)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp [delta_add, hx, hy]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [delta_neg, hx]
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp [delta_mul, hx, hy]

omit hp in
theorem mem_deltaLocus {x : C} :
    x ∈ deltaLocus p f ↔ f (delta p x) = delta p (f x) := Iff.rfl

omit hp in
private theorem delta_prod {A : Type*} [CommRing A] [DeltaRing p A] (a b : A) :
    delta p (a * b) = (a ^ p + p * delta p a) * delta p b + b ^ p * delta p a := by
  rw [delta_mul]
  ring

/-- Divide by any unit lying in the locus. -/
theorem mem_deltaLocus_of_mul_mem {x y : C} (hu : IsUnit x)
    (hx : x ∈ deltaLocus p f) (hy : x * y ∈ deltaLocus p f) : y ∈ deltaLocus p f := by
  rw [mem_deltaLocus] at hx hy ⊢
  rw [delta_prod, map_add, map_mul, map_add, map_pow, map_mul, map_natCast, map_mul, map_pow,
    hx, map_mul, delta_prod, add_left_inj, ← frobenius_apply] at hy
  exact ((hu.map f).map (frobenius p D)).isRegular.left hy

omit hp in
/-- Test commutation with δ on elements approximating all elements modulo
each power of the source ideal. -/
theorem isDeltaMap_of_dense {I : Ideal C} {J : Ideal D} [hs : IsHausdorff J D]
    (hpI : (p : C) ∈ I) (hf : I.map f ≤ J)
    (hdense : ∀ (n : ℕ) (x : C), ∃ y ∈ deltaLocus p f, x - y ∈ I ^ n) :
    IsDeltaMap p f := by
  have hpJ : (p : D) ∈ J := by
    rw [← map_natCast f]
    exact hf (mem_map_of_mem _ hpI)
  have hm {n : ℕ} {a : C} (ha : a ∈ I ^ n) : f a ∈ J ^ n := by
    apply (show (I.map f) ^ n ≤ J ^ n by gcongr)
    rw [← Ideal.map_pow]
    exact mem_map_of_mem _ ha
  refine ⟨fun x ↦ sub_eq_zero.mp <| hs.haus _ fun n ↦ SModEq.zero.mpr ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  obtain ⟨y, hy, hx⟩ := hdense (n + 1) x
  have h₁ := hm (delta_sub_delta_mem_pow hpI hx)
  have h₂ := hm hx
  rw [map_sub] at h₂
  rw [map_sub, (mem_deltaLocus f).mp hy] at h₁
  rw [← sub_sub_sub_cancel_right _ _ (delta p (f y))]
  exact sub_mem h₁ (delta_sub_delta_mem_pow hpJ h₂)

end TauCeti.DeltaRing
