/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularCompletion
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Injectivity and range of completed coordinate evaluation

A polynomial evaluation reflecting divisibility by `p` extends
injectively to the completion if the target is `p`-torsion-free.
Two successive approximation arguments identify the range with that
of a second map from a derived complete ring.
-/

public noncomputable section

open Ideal AdicCompletion

universe u

namespace TauCeti.Prismatic.Nygaard

variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] (p : ℕ)
  [IsAdicComplete (span {(p : T)}) T] (f : R →+* T) (g : A →+* T)

local notation "C" => AdicCompletion (span (singleton (p : R))) R
local notation "F" => completedEvaluation p f

theorem completedEvaluation_approx (x : C) :
    ∃ a : R, ∃ y : C, x = algebraMap R C a + p * y := by
  obtain ⟨a, ha⟩ := exists_algebraMap_pow_dvd_sub x 1
  rw [map_natCast, pow_one] at ha
  obtain ⟨y, hy⟩ := ha
  exact ⟨a, y, by rw [← hy, add_sub_cancel]⟩

theorem completedEvaluation_injective (hp : IsLeftRegular (p : T))
    (hr : ∀ a, (p : T) ∣ f a → (p : R) ∣ a) : Function.Injective (F) := by
  have h (x : C) (hx : F x = 0) : (p : C) ∣ x := by
    obtain ⟨a, y, rfl⟩ := completedEvaluation_approx p x
    rw [map_add, map_mul, map_natCast, completedEvaluation, liftOfComplete_algebraMap] at hx
    have ha := hr a ⟨-(F y), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hx⟩
    exact dvd_add (by simpa only [map_natCast] using map_dvd (algebraMap R C) ha)
      (dvd_mul_right _ _)
  have hall (n : ℕ) (x : C) (hx : F x = 0) : (p : C) ^ n ∣ x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, rfl⟩ := h x hx
      rw [map_mul, map_natCast] at hx
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih y (hp (hx.trans (mul_zero _).symm)))
  intro x y he
  refine (IsHausdorff.eq_iff_smodEq (I := span {(p : C)})).mpr fun n ↦ ?_
  rw [TauCeti.sModEq_span_singleton_pow_iff]
  exact hall n _ (by rw [map_sub, he, sub_self])

theorem completedEvaluation_range (hc : IsDerivedComplete (span {(p : A)}) A)
    (hfg : ∀ a, ∃ b, g b = f a)
    (hgf : ∀ b, ∃ a b', g b = f a + (p : T) * g b') :
    Set.range (F) = Set.range g := by
  have hf : IsDerivedComplete (span {(p : C)}) C := IsDerivedComplete.of_isAdicComplete
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine hc.mem_range_of_approx (f' := (p : T)) (mem_span_singleton_self _)
      g.toAddMonoidHom (fun b ↦ ?_) (F) (fun z ↦ ?_) x
    · exact (map_mul g _ _).trans (by rw [map_natCast]; rfl)
    · obtain ⟨a, y, rfl⟩ := completedEvaluation_approx p z
      obtain ⟨b, hb⟩ := hfg a
      refine ⟨b, y, ?_⟩
      rw [map_add, map_mul, map_natCast, completedEvaluation, liftOfComplete_algebraMap, ← hb]
      rfl
  · rintro _ ⟨b, rfl⟩
    refine hf.mem_range_of_approx (f' := (p : T)) (mem_span_singleton_self _)
      (F).toAddMonoidHom (fun a ↦ ?_) g (fun z ↦ ?_) b
    · exact (map_mul (F) _ _).trans (by rw [map_natCast]; rfl)
    · obtain ⟨a, y, hy⟩ := hgf z
      refine ⟨algebraMap R C a, y, ?_⟩
      change g z = F (algebraMap R C a) + p * g y
      rw [completedEvaluation, liftOfComplete_algebraMap]
      exact hy

end TauCeti.Prismatic.Nygaard
