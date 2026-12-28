/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable

/-!
# Products of simplicial sets with marked maps

The product of two simplicial sets with marked maps has as marked maps those which are marked in one
variable and constant in the other. For an uncountable regular cardinal `κ`, products of
`κ`-presentable simplicial sets with marked maps are `κ`-presentable.

## Main definitions and results

* `SSet.ShapeMarked.prod`: the product.
* `SSet.hasCardinalLT_N_tensorObj`: products of `κ`-small simplicial sets are `κ`-small.
* `SSet.ShapeMarked.isCardinalPresentable_prod`: products of `κ`-presentable objects.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe w u v

namespace SSet

/-- The product of two `κ`-small simplicial sets is `κ`-small. -/
lemma hasCardinalLT_N_tensorObj {κ : Cardinal.{w}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    {X Y : SSet.{u}} (hX : HasCardinalLT X.N κ) (hY : HasCardinalLT Y.N κ) :
    HasCardinalLT (X ⊗ Y : SSet.{u}).N κ := by
  rw [hasCardinalLT_N_iff hκ] at hX hY ⊢
  refine (hasCardinalLT_prod hκ.le hX hY).of_injective
    (fun x : Σ m : ℕ, (X ⊗ Y : SSet.{u}) _⦋m⦌ ↦
      ((⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩) : (Σ m : ℕ, X _⦋m⦌) × Σ m : ℕ, Y _⦋m⦌)) ?_
  rintro ⟨m, x, y⟩ ⟨m', x', y'⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h₁⟩, -, h₂⟩ := h
  rw [eq_of_heq h₁, eq_of_heq h₂]

namespace ShapeMarked

variable {ι : Type v} {T : ι → SSet.{u}}

/-- The product of two simplicial sets with marked maps. The marked maps are marked in one variable
and constant in the other. -/
@[expose, simps! right]
def prod (A B : ShapeMarked T) : ShapeMarked T :=
  mk (A.right ⊗ B.right) (fun i ↦ A.Label i × B.right _⦋0⦌ ⊕ A.right _⦋0⦌ × B.Label i) fun _ ↦
    Sum.elim (fun m ↦ lift (A.marked m.1) (const m.2)) fun m ↦ lift (const m.1) (B.marked m.2)

@[simp]
lemma marked_prod_inl (A B : ShapeMarked T) {i : ι} (m : A.Label i) (b : B.right _⦋0⦌) :
    (prod A B).marked (i := i) (.inl (m, b)) = lift (A.marked m) (const b) := (rfl)

@[simp]
lemma marked_prod_inr (A B : ShapeMarked T) {i : ι} (a : A.right _⦋0⦌) (m : B.Label i) :
    (prod A B).marked (i := i) (.inr (a, m)) = lift (const a) (B.marked m) := (rfl)

/-- Products of `κ`-presentable simplicial sets with marked maps are `κ`-presentable. -/
theorem isCardinalPresentable_prod {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w}
    {T : ι → SSet.{w}} [∀ i, IsCardinalPresentable (T i) κ] (hκ : Cardinal.aleph0 < κ)
    (A B : ShapeMarked T) [IsCardinalPresentable A κ] [IsCardinalPresentable B κ] :
    IsCardinalPresentable (prod A B) κ := by
  obtain ⟨hA, hA'⟩ := (isCardinalPresentable_iff hκ A).1 ‹_›
  obtain ⟨hB, hB'⟩ := (isCardinalPresentable_iff hκ B).1 ‹_›
  refine (isCardinalPresentable_iff hκ _).2 ⟨hasCardinalLT_N_tensorObj hκ hA hB, ?_⟩
  have h₀ {X : SSet.{w}} (hX : HasCardinalLT X.N κ) : HasCardinalLT (X _⦋0⦌) κ :=
    ((hasCardinalLT_N_iff hκ _).1 hX).of_injective (fun x ↦ ⟨0, x⟩) fun x y h ↦
      eq_of_heq (Sigma.mk.inj h).2
  refine ((hasCardinalLT_sum_iff _ _ _ hκ.le).2 ⟨hasCardinalLT_prod hκ.le hA' (h₀ hB),
    hasCardinalLT_prod hκ.le (h₀ hA) hB'⟩).of_surjective
      (Sum.elim (fun x ↦ ⟨x.1.1, .inl (x.1.2, x.2)⟩) fun x ↦ ⟨x.2.1, .inr (x.1, x.2.2)⟩) ?_
  rintro ⟨i, ⟨m, b⟩ | ⟨a, m⟩⟩
  exacts [⟨.inl (⟨i, m⟩, b), rfl⟩, ⟨.inr (a, ⟨i, m⟩), rfl⟩]

end ShapeMarked

end SSet

end
