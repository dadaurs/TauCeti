/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The monad of a bicategorical adjunction

An adjunction induces a monoid in the monoidal category of endomorphisms.
For a reflection the multiplication is invertible and the two insertions
of the unit agree up to unitors.
-/

public section

namespace CategoryTheory.Bicategory.Adjunction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  (adj : Adjunction f g)

/-- Multiplication of the monad, given by the counit. -/
def monadMul : (f ≫ g) ≫ f ≫ g ⟶ f ≫ g :=
  (α_ f g (f ≫ g)).hom ≫ f ◁ ((α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom)

theorem unit_monadMul : adj.unit ▷ (f ≫ g) ≫ adj.monadMul = (λ_ (f ≫ g)).hom := by
  calc
    _ = (α_ (𝟙 a) f g).inv ≫ leftZigzag adj.unit adj.counit ▷ g ≫
        (ρ_ f).hom ▷ g := by unfold monadMul leftZigzag; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

theorem monadMul_unit : (f ≫ g) ◁ adj.unit ≫ adj.monadMul = (ρ_ (f ≫ g)).hom := by
  calc
    _ = (α_ f g (𝟙 a)).hom ≫ f ◁ rightZigzag adj.unit adj.counit ≫
        f ◁ (λ_ g).hom := by unfold monadMul rightZigzag; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

instance isIso_monadMul [IsIso adj.counit] : IsIso adj.monadMul := by
  unfold monadMul
  infer_instance

theorem monadMul_assoc :
    adj.monadMul ▷ (f ≫ g) ≫ adj.monadMul =
      (α_ (f ≫ g) (f ≫ g) (f ≫ g)).hom ≫ (f ≫ g) ◁ adj.monadMul ≫ adj.monadMul := by
  unfold monadMul
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (adj.counit ▷ (g ≫ f) ≫ 𝟙 b ◁ adj.counit) ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The monad of an adjunction, as a monoid object in endomorphisms. -/
@[instance_reducible]
def toMonObj : MonObj (f ≫ g) where
  one := adj.unit
  mul := adj.monadMul
  one_mul := adj.unit_monadMul
  mul_one := adj.monadMul_unit
  mul_assoc := adj.monadMul_assoc

/-- The two ways of inserting a unit agree in an idempotent monad. -/
theorem unit_whisker_eq [IsIso adj.monadMul] :
    (λ_ (f ≫ g)).inv ≫ adj.unit ▷ (f ≫ g) =
      (ρ_ (f ≫ g)).inv ≫ (f ≫ g) ◁ adj.unit := by
  rw [← cancel_mono adj.monadMul, Category.assoc, Category.assoc,
    adj.unit_monadMul, adj.monadMul_unit, Iso.inv_hom_id, Iso.inv_hom_id]

end CategoryTheory.Bicategory.Adjunction
