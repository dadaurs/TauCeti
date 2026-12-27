/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Tactic.Abel

/-!
# Exchanging lifts in an extension with abelian quotient

In additive coordinates on the fibres of a group extension, the difference
between the products in the two orders is a crossed homomorphism separately
in each input. This controls the defect of multiplicativity when a new
coordinate is prepended to an ordered system of lifts.
-/

public section

namespace TauCeti.ContCohomology

variable {G M E : Type*} [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [Group E]

/-- Additive differences of fibre coordinates transform by the quotient action. -/
structure FibreCoordinates (π : E →* G) (M : Type*) [AddCommGroup M] [DistribMulAction G M] where
  /-- Value of an element in its fibre over the quotient. -/
  coord : E → M
  /-- Differences transform by the action when the projected factors agree. -/
  sub_mul : ∀ a b c d : E, π a = π b → π c = π d →
    coord (a * c) - coord (b * d) = coord a - coord b + π a • (coord c - coord d)

namespace FibreCoordinates

variable {π : E →* G} (T : FibreCoordinates π M)

/-- The change of fibre coordinate when two factors are exchanged. -/
def exchange (a b : E) : M := T.coord (a * b) - T.coord (b * a)

theorem exchange_swap (a b : E) : T.exchange a b = -T.exchange b a := by
  rw [exchange, exchange, neg_sub]

@[simp]
theorem exchange_one (b : E) : T.exchange 1 b = 0 := by simp [exchange]

theorem exchange_mul_left (a b c : E) :
    T.exchange (a * b) c = T.exchange a c + π a • T.exchange b c := by
  have h := T.sub_mul a a (b * c) (c * b) rfl (by rw [map_mul, map_mul, mul_comm])
  have k := T.sub_mul (a * c) (c * a) b b (by rw [map_mul, map_mul, mul_comm]) rfl
  simp only [sub_self, zero_add, add_zero, smul_zero, mul_assoc] at h k
  simp only [exchange, mul_assoc]
  rw [add_comm, ← h, ← k, sub_add_sub_cancel]

theorem exchange_mul_right (a b c : E) :
    T.exchange a (b * c) = T.exchange a b + π b • T.exchange a c := by
  rw [T.exchange_swap a, T.exchange_mul_left, T.exchange_swap b, T.exchange_swap c,
    smul_neg, neg_add, neg_neg, neg_neg]

variable {D : Type*} [Group D]

/-- Defect of a lift, measured relative to its value on the product. -/
def defect (s : D → E) (x y : D) : M := T.coord (s x * s y) - T.coord (s (x * y))

theorem defect_apply (s : D → E) (x y : D) :
    T.defect s x y = T.coord (s x * s y) - T.coord (s (x * y)) := (rfl)

theorem defect_prepend (a : D →* E) (s : D → E)
    (hs : ∀ x y, π (s (x * y)) = π (s x) * π (s y)) (x y : D) :
    T.defect (fun g ↦ a g * s g) x y =
      π (a x) • T.exchange (s x) (a y) + π (a (x * y)) • T.defect s x y := by
  have h := T.sub_mul (s x * a y) (a y * s x) (s y) (s y)
    (by rw [map_mul, map_mul, mul_comm]) rfl
  have k := T.sub_mul (a x) (a x) (s x * a y * s y) (a y * s x * s y) rfl
    (by simp only [map_mul]; rw [mul_comm (π (s x))])
  have l := T.sub_mul (a (x * y)) (a (x * y)) (s x * s y) (s (x * y)) rfl
    ((map_mul π _ _).trans (hs x y).symm)
  simp only [sub_self, smul_zero, add_zero] at h
  rw [sub_self, zero_add, h] at k
  rw [sub_self, zero_add] at l
  rw [exchange, defect, defect, ← k, ← l, map_mul a]
  simp only [mul_assoc, sub_add_sub_cancel]

end FibreCoordinates

end TauCeti.ContCohomology
