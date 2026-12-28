/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ULift
import Mathlib.Data.Fintype.EquivFin

/-!
# The triangle of intervals

The poset `TauCeti.Triangle n` of pairs `i ≤ j` in `{0, …, n}`, ordered componentwise, indexes the
grids that present a chain of `n` morphisms as the diagonal of a compactification. We record its
order in terms of the two coordinates, together with that of the prism `Triangle n × {0, 1}`.
-/

@[expose] public section

universe u

namespace TauCeti

/-- The poset of pairs `i ≤ j` of elements of `{0, …, n}`, ordered componentwise. -/
abbrev Triangle (n : ℕ) : Type u := ULift.{u} {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

namespace Triangle

variable {n : ℕ}

/-- The first coordinate. -/
def row (t : Triangle.{u} n) : ℕ := t.down.val.1

/-- The second coordinate. -/
def col (t : Triangle.{u} n) : ℕ := t.down.val.2

lemma row_le_col (t : Triangle.{u} n) : t.row ≤ t.col := t.down.property

lemma col_le (t : Triangle.{u} n) : t.col ≤ n := Nat.le_of_lt_succ t.down.val.2.isLt

lemma le_iff {t t' : Triangle.{u} n} : t ≤ t' ↔ t.row ≤ t'.row ∧ t.col ≤ t'.col := Iff.rfl

lemma ext_iff' {t t' : Triangle.{u} n} : t = t' ↔ t.row = t'.row ∧ t.col = t'.col := by
  rw [le_antisymm_iff, le_iff, le_iff]
  lia

/-- The pair with given coordinates. -/
def mk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : Triangle.{u} n :=
  ⟨⟨(⟨i, by lia⟩, ⟨j, by lia⟩), hij⟩⟩

@[simp] lemma row_mk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : (mk i j hij hj).row = i := rfl

@[simp] lemma col_mk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : (mk i j hij hj).col = j := rfl

/-- The point of the diagonal in the same column. -/
def diag (t : Triangle.{u} n) : Triangle.{u} n := mk t.col t.col le_rfl t.col_le

@[simp] lemma row_diag (t : Triangle.{u} n) : t.diag.row = t.col := rfl

@[simp] lemma col_diag (t : Triangle.{u} n) : t.diag.col = t.col := rfl

lemma le_diag (t : Triangle.{u} n) : t ≤ t.diag := le_iff.2 ⟨t.row_le_col, le_rfl⟩

/-- The prism over the triangle, ordered componentwise. -/
def Prism (n : ℕ) : Type u := Triangle.{u} n × ULift.{u} (Fin 2)

namespace Prism

instance : PartialOrder (Prism.{u} n) :=
  inferInstanceAs (PartialOrder (Triangle.{u} n × ULift.{u} (Fin 2)))

instance : Finite (Prism.{u} n) :=
  inferInstanceAs (Finite (Triangle.{u} n × ULift.{u} (Fin 2)))

/-- The level of an element of the prism. -/
def level (z : Prism.{u} n) : ℕ := z.2.down

lemma level_lt (z : Prism.{u} n) : z.level < 2 := z.2.down.isLt

lemma le_iff {z z' : Prism.{u} n} :
    z ≤ z' ↔ z.1.row ≤ z'.1.row ∧ z.1.col ≤ z'.1.col ∧ z.level ≤ z'.level :=
  (Prod.le_def).trans ((and_congr Triangle.le_iff Iff.rfl).trans and_assoc)

lemma ext_iff' {z z' : Prism.{u} n} :
    z = z' ↔ z.1.row = z'.1.row ∧ z.1.col = z'.1.col ∧ z.level = z'.level := by
  rw [le_antisymm_iff, le_iff, le_iff]
  lia

/-- The element of the bottom of the prism over a pair. -/
def bot (t : Triangle.{u} n) : Prism.{u} n := (t, ⟨0⟩)

/-- The element of the top of the prism over a pair. -/
def top (t : Triangle.{u} n) : Prism.{u} n := (t, ⟨1⟩)

@[simp] lemma bot_fst (t : Triangle.{u} n) : (bot t).1 = t := rfl
@[simp] lemma top_fst (t : Triangle.{u} n) : (top t).1 = t := rfl
@[simp] lemma level_bot (t : Triangle.{u} n) : (bot t).level = 0 := rfl
@[simp] lemma level_top (t : Triangle.{u} n) : (top t).level = 1 := rfl

lemma eq_bot_or_eq_top (z : Prism.{u} n) : z = bot z.1 ∨ z = top z.1 := by
  have := z.level_lt
  rw [ext_iff', ext_iff']
  simp only [bot_fst, top_fst, level_bot, level_top]
  lia

end Prism

end Triangle

end TauCeti
