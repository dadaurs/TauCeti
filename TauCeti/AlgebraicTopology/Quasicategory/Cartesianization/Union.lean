/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension

/-!
# Restriction of cones over a union

Let `p : X ⟶ C` be a diagram and `S` a subcomplex of its indexing shape. If restriction of
cones to `S` is a trivial fibration over each of two subcomplexes and also over their
intersection, it is a trivial fibration over the union. This relative form of gluing is used
for the two upper sets over an exact square in a cartesianization shape.
-/

public section

universe u

open CategoryTheory MorphismProperty SSet.Subcomplex

namespace SSet.slice

variable {X C : SSet.{u}} {A B D : X.Subcomplex}

/-- The restriction from cones over the larger subdiagram to cones over the smaller subdiagram
is a trivial fibration. -/
def TrivialRestriction (p : X ⟶ C) (h : A ≤ B) : Prop :=
  (monomorphisms SSet.{u}).rlp (map (homOfLE h) (𝟙 C) (by simp) :
    slice (B.ι ≫ p) ⟶ slice (A.ι ≫ p))

namespace TrivialRestriction

variable {p : X ⟶ C}

/-- Trivial restrictions compose. -/
theorem trans {h : A ≤ B} {k : B ≤ D} (ha : TrivialRestriction p h)
    (hb : TrivialRestriction p k) : TrivialRestriction p (h.trans k) :=
  rlp_map_comp (by simp) (by simp) hb ha

/-- Attaching a piece along a trivial restriction induces a trivial restriction. -/
theorem attach {E : X.Subcomplex} (sq : Subcomplex.BicartSq A B D E)
    (h : TrivialRestriction p sq.le₁₂) : TrivialRestriction p sq.le₃₄ := by
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_map_of_isPushout sq.isPushout (p := E.ι ≫ p) (pA := A.ι ≫ p)
      (pB := B.ι ≫ p) (pD := D.ι ≫ p) (by simp) (by simp) (by simp) (by simp)) h

/-- Triviality of restriction over a pair of subcomplexes may be tested on any isomorphic
presentation by monomorphisms. -/
theorem range_iff {K L : SSet.{u}} (i : K ⟶ L) (j : L ⟶ X) [Mono i] [Mono j]
    (p : X ⟶ C) :
    TrivialRestriction p (Subfunctor.range_comp_le i j) ↔
      (monomorphisms SSet.{u}).rlp (map i (𝟙 C) (by simp) :
        slice (j ≫ p) ⟶ slice (i ≫ j ≫ p)) := by
  let a := toRange (i ≫ j)
  let b := toRange j
  let k := Subcomplex.homOfLE (Subfunctor.range_comp_le i j)
  have e : a ≫ k = i ≫ b := by
    rw [← cancel_mono (Subcomplex.range j).ι, Category.assoc, Category.assoc]
    simp [a, b, k]
  let s := (map a (𝟙 C) (by simp [a]) :
    slice ((Subcomplex.range (i ≫ j)).ι ≫ p) ⟶ slice (i ≫ j ≫ p))
  let t := (map b (𝟙 C) (by simp [b]) :
    slice ((Subcomplex.range j).ι ≫ p) ⟶ slice (j ≫ p))
  have : IsIso s := by unfold s a; infer_instance
  have : IsIso t := by unfold t b; infer_instance
  rw [TrivialRestriction, ← (monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso _ s,
    ← (monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso t _]
  unfold s t
  rw [map_comp, map_comp]
  apply iff_of_eq
  congr 2

variable [Quasicategory C]

/-- A trivial restriction can be cancelled from a composite of restrictions. -/
theorem of_trans {h : A ≤ B} {k : B ≤ D} (ha : TrivialRestriction p h)
    (hd : TrivialRestriction p (h.trans k)) : TrivialRestriction p k :=
  rlp_map_of_comp_right (by simp) (by simp) ha hd

/-- If restriction to `S` is trivial on two pieces and on their intersection, it is trivial
on their union. -/
theorem sup {S : X.Subcomplex}
    (hA : TrivialRestriction p (inf_le_left : A ⊓ S ≤ A))
    (hB : TrivialRestriction p (inf_le_left : B ⊓ S ≤ B))
    (hAB : TrivialRestriction p (inf_le_left : (A ⊓ B) ⊓ S ≤ A ⊓ B)) :
    TrivialRestriction p (inf_le_left : (A ⊔ B) ⊓ S ≤ A ⊔ B) := by
  have sq₁ : Subcomplex.BicartSq (A ⊓ S) A ((A ⊔ B) ⊓ S) (A ⊔ (B ⊓ S)) := by
    constructor
    · ext n x
      change (_ ∨ (_ ∨ _) ∧ _) ↔ (_ ∨ _ ∧ _)
      tauto
    · rw [← inf_assoc, inf_sup_self]
  have sq₂ : Subcomplex.BicartSq ((A ⊓ B) ⊓ S) (A ⊓ B) (B ⊓ S) ((A ⊓ B) ⊔ (B ⊓ S)) := by
    exact ⟨rfl, by rw [← inf_assoc, inf_eq_left.mpr inf_le_right]⟩
  have sq₃ : Subcomplex.BicartSq ((A ⊓ B) ⊔ (B ⊓ S)) B (A ⊔ (B ⊓ S)) (A ⊔ B) := by
    constructor
    · rw [sup_left_comm, sup_inf_self]
    · ext n x
      change (_ ∧ (_ ∨ _ ∧ _)) ↔ (_ ∧ _ ∨ _ ∧ _)
      tauto
  exact (attach sq₁ hA).trans (attach sq₃ (of_trans (attach sq₂ hAB) hB))

end TrivialRestriction

end SSet.slice
