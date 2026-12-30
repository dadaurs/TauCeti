/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions from one triangle identity

Let `f : a ⟶ b` and `g : b ⟶ a` be 1-morphisms of a bicategory with 2-morphisms `η : 𝟙 ⟶ f ≫ g` and
`ε : g ≫ f ⟶ 𝟙`. If the right triangle identity holds then the left zigzag `f ⟶ f` is idempotent.
Hence if it is also invertible, it is the identity, and `η` and `ε` are the unit and counit of an
adjunction. Mathlib has the idempotence of the right zigzag, and uses it for equivalences.

## Main results

* `CategoryTheory.Bicategory.leftZigzag_idempotent_of_right_triangle`: the left zigzag is idempotent
  if the right triangle identity holds.
* `CategoryTheory.Bicategory.Adjunction.ofIsIsoLeftZigzag`: the resulting adjunction.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- If the right triangle identity holds then the left zigzag is idempotent. -/
theorem leftZigzag_idempotent_of_right_triangle
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (h : rightZigzag η ε = (ρ_ _).hom ≫ (λ_ _).inv) :
    leftZigzag η ε ⊗≫ leftZigzag η ε = leftZigzag η ε := by
  dsimp only [leftZigzag]
  calc
    _ = η ▷ f ⊗≫ (𝟙 a ◁ f ◁ ε ≫ η ▷ (f ≫ 𝟙 b)) ⊗≫ f ◁ ε := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ η ≫ η ▷ (f ≫ g)) ▷ f ⊗≫ f ◁ ((g ≫ f) ◁ ε ≫ ε ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = η ▷ f ⊗≫ f ◁ rightZigzag η ε ▷ f ⊗≫ f ◁ ε := by
      rw [whisker_exchange, whisker_exchange, rightZigzag]; bicategory
    _ = η ▷ f ⊗≫ f ◁ ε := by
      rw [h]; bicategory

namespace Adjunction

/-- An adjunction from 2-morphisms that satisfy the right triangle identity and whose left zigzag is
invertible. -/
def ofIsIsoLeftZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : rightZigzag η ε = (ρ_ _).hom ≫ (λ_ _).inv) [IsIso (leftZigzag η ε)] :
    Bicategory.Adjunction f g where
  unit := η
  counit := ε
  left_triangle := by
    rw [← cancel_epi (leftZigzag η ε ≫ (ρ_ f).hom ≫ (λ_ f).inv)]
    calc
      _ = leftZigzag η ε ⊗≫ leftZigzag η ε := by bicategory
      _ = leftZigzag η ε := leftZigzag_idempotent_of_right_triangle _ _ h
      _ = _ := by simp
  right_triangle := h

@[simp]
lemma ofIsIsoLeftZigzag_unit (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (h) [IsIso (leftZigzag η ε)] :
    (ofIsIsoLeftZigzag η ε h).unit = η :=
  (rfl)

@[simp]
lemma ofIsIsoLeftZigzag_counit (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (h)
    [IsIso (leftZigzag η ε)] : (ofIsIsoLeftZigzag η ε h).counit = ε :=
  (rfl)

end Adjunction

end CategoryTheory.Bicategory
