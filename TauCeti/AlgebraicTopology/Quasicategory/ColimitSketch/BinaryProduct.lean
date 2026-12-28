/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ProductMonoid
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Binary

/-!
# The product of two objects as a functor of nerves

Let `C` be a category with finite products. The product is a functor `N(C) × N(C) ⟶ N(C)`
(`CategoryTheory.nerve.tensor`). We record that it is equivalent to the product of families
indexed by a set with two elements, and that it is associative.

## Main definitions

* `CategoryTheory.nerve.pair`: the isomorphism `N(C) × N(D) ⟶ N(C × D)`.
* `CategoryTheory.nerve.tensor`: the functor `(X, Y) ↦ X × Y`.
-/

public section

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace CategoryTheory.nerve

variable (C D : Type u) [Category.{v} C] [Category.{v} D]

/-- The nerve of a product is the product of the nerves. -/
@[expose]
def pair : nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app _ := ↾fun p ↦ Functor.prod' p.1 p.2

lemma pair_comp_lift : pair C D ≫
    CartesianMonoidalCategory.lift (nerveMap (Prod.fst C D)) (nerveMap (Prod.snd C D)) = 𝟙 _ := rfl

lemma lift_comp_pair :
    CartesianMonoidalCategory.lift (nerveMap (Prod.fst C D)) (nerveMap (Prod.snd C D)) ≫
      pair C D = 𝟙 _ := rfl

variable {C D}

lemma lift_nerveMap_pair {E : Type u} [Category.{v} E] (F : E ⥤ C) (G : E ⥤ D) :
    CartesianMonoidalCategory.lift (nerveMap F) (nerveMap G) ≫ pair C D =
      nerveMap (F.prod' G) := rfl

variable (C) in
/-- The functor `(X, Y) ↦ X × Y` on nerves. -/
@[expose]
def tensor [MonoidalCategory C] : nerve C ⊗ nerve C ⟶ nerve C :=
  pair C C ≫ nerveMap (MonoidalCategory.tensor C)

/-- The vertex of the nerve given by an object. -/
@[expose]
def objVertex (X : C) : nerve C _⦋0⦌ := nerveEquiv.symm X

/-- Fixing the first factor. -/
lemma lift_const_tensor [MonoidalCategory C] (X : C) :
    CartesianMonoidalCategory.lift (SSet.const (objVertex X)) (𝟙 (nerve C)) ≫ tensor C =
      nerveMap (tensorLeft X) := by
  have h : (SSet.const (objVertex X) : nerve C ⟶ nerve C) =
      nerveMap ((Functor.const C).obj X) := rfl
  have h' : ((Functor.const C).obj X).prod' (𝟭 C) ⋙ MonoidalCategory.tensor C = tensorLeft X :=
    Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by simp
  rw [h, ← h']
  rfl

/-- Fixing the second factor. -/
lemma lift_id_const_tensor [MonoidalCategory C] (X : C) :
    CartesianMonoidalCategory.lift (𝟙 (nerve C)) (SSet.const (objVertex X)) ≫ tensor C =
      nerveMap (tensorRight X) := by
  have h : (SSet.const (objVertex X) : nerve C ⟶ nerve C) =
      nerveMap ((Functor.const C).obj X) := rfl
  have h' : (𝟭 C).prod' ((Functor.const C).obj X) ⋙ MonoidalCategory.tensor C = tensorRight X :=
    Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by simp
  rw [h, ← h']
  rfl

/-- **Associativity.** For a fixed object `S`, the functors `X × (S × Y)` and `(X × S) × Y` of `X`
and `Y` are equivalent. -/
lemma equivalentFunctors_tensor_assoc [MonoidalCategory C] (S : C) :
    EquivalentFunctors (nerve C ◁ nerveMap (tensorLeft S) ≫ tensor C)
      (nerveMap (tensorRight S) ▷ nerve C ≫ tensor C) := by
  have h₁ : nerve C ◁ nerveMap (tensorLeft S) ≫ tensor C = pair C C ≫
    nerveMap ((𝟭 C).prod (tensorLeft S) ⋙ MonoidalCategory.tensor C) := rfl
  have h₂ : nerveMap (tensorRight S) ▷ nerve C ≫ tensor C = pair C C ≫
    nerveMap ((tensorRight S).prod (𝟭 C) ⋙ MonoidalCategory.tensor C) := rfl
  rw [h₁, h₂]
  refine (EquivalentFunctors.nerveMap ?_).comp_left _
  exact NatIso.ofComponents (fun X ↦ (α_ X.1 S X.2).symm) fun f ↦ by
    simp [← id_tensorHom, ← tensorHom_id]

/-- The product with the unit is the identity. -/
lemma equivalentFunctors_tensorLeft_unit [MonoidalCategory C] :
    EquivalentFunctors (nerveMap (tensorLeft (𝟙_ C))) (𝟙 (nerve C)) :=
  .nerveMap (leftUnitorNatIso C)

section

variable [CartesianMonoidalCategory C] [HasFiniteProducts C]

private noncomputable def finTwoProductIso (G : Fin 2 → C) : ∏ᶜ G ≅ G 0 ⊗ G 1 where
  hom := CartesianMonoidalCategory.lift (Limits.Pi.π G 0) (Limits.Pi.π G 1)
  inv := Limits.Pi.lift (Fin.cases (fst _ _) (Fin.cases (snd _ _) nofun))
  hom_inv_id := by
    refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    fin_cases j
    · exact lift_fst _ _
    · exact lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp, limit.lift_π]
      rfl
    · rw [Category.assoc, lift_snd, Category.id_comp, limit.lift_π]
      rfl

private lemma finTwoProductIso_naturality {G H : Fin 2 → C} (f : ∀ j, G j ⟶ H j) :
    Limits.Pi.map f ≫ (finTwoProductIso H).hom = (finTwoProductIso G).hom ≫ (f 0 ⊗ₘ f 1) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [finTwoProductIso]

end

/-- The product of two objects is the product of the family with these members. -/
lemma equivalentFunctors_finTwoIso_nerveProduct [CartesianMonoidalCategory C]
    [HasFiniteProducts C] :
    EquivalentFunctors ((piObj.finTwoIso fun _ : Fin 2 ↦ nerve C).hom ≫
      TauCeti.nerveProduct C (Fin 2)) (tensor C) := by
  let F : Fin 2 → C × C ⥤ C := ![Prod.fst C C, Prod.snd C C]
  have h : (piObj.finTwoIso fun _ : Fin 2 ↦ nerve C).hom =
      pair C C ≫ piObj.lift fun i ↦ nerveMap (F i) :=
    piObj.hom_ext fun j ↦ by fin_cases j <;> rfl
  rw [h, Category.assoc, TauCeti.lift_nerveProduct, tensor]
  refine (EquivalentFunctors.nerveMap ?_).comp_left _
  exact NatIso.ofComponents (fun X ↦ finTwoProductIso fun j ↦ (F j).obj X) fun {X Y} f ↦
    finTwoProductIso_naturality fun j ↦ (F j).map f

end CategoryTheory.nerve

end
