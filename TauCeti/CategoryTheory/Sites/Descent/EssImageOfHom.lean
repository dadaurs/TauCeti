/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data that receive a morphism from an effective descent datum

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `f i : X i ⟶ S` a family of morphisms
and `D` a descent datum for `F` relative to `f`. The datum `D` is *effective* if it lies in the
essential image of `F.toDescentData f`.

Suppose that the restriction of `D` along `v₁ : S₁ ⟶ S` to a family `f₁` receives a morphism `θ`
from an effective descent datum `D₁`. The morphism `θ` need not be an isomorphism. This file
shows that the restriction of `D` to a family `f₂` over a morphism `S₂ ⟶ S₁` is effective as soon
as the pullbacks of the components of `θ` to the members of `f₂` are isomorphisms. The typical
case is a morphism from a free object to a locally free one, which is an isomorphism over an open
part of `S₁` only.

## Main results

* `CategoryTheory.Pseudofunctor.DescentData.isIso_of_isIso_hom`: a morphism of descent data whose
  components are isomorphisms is an isomorphism.
* `CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_pullFunctor_obj_of_hom`: the
  criterion above.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
-/

public section

universe t t₁ t₂ v' v u' u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.DescentData

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {S : C} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- A morphism of descent data whose components are isomorphisms is an isomorphism. -/
lemma isIso_of_isIso_hom {D₁ D₂ : F.DescentData f} (φ : D₁ ⟶ D₂) [∀ i, IsIso (φ.hom i)] :
    IsIso φ :=
  (isoMk (fun i ↦ asIso (φ.hom i)) φ.comm).isIso_hom

variable {S₁ : C} {v₁ : S₁ ⟶ S} {ι₁ : Type t₁} {X₁ : ι₁ → C} {f₁ : ∀ k, X₁ k ⟶ S₁}
  {α₁ : ι₁ → ι} {x₁ : ∀ k, X₁ k ⟶ X (α₁ k)}
  {S₂ : C} {v₂ : S₂ ⟶ S₁} {ι₂ : Type t₂} {X₂ : ι₂ → C} {f₂ : ∀ k, X₂ k ⟶ S₂}
  {α₂ : ι₂ → ι₁} {x₂ : ∀ k, X₂ k ⟶ X₁ (α₂ k)}
  {v : S₂ ⟶ S} {α : ι₂ → ι} {x : ∀ k, X₂ k ⟶ X (α k)}

/-- **A descent datum is effective where a morphism from an effective datum is invertible.** Let
`D` be a descent datum relative to a family `f`, and `θ : D₁ ⟶ D|_{f₁}` a morphism from an
effective descent datum to the restriction of `D` to a family `f₁` over `v₁ : S₁ ⟶ S`. Let `f₂`
be a family over `v₂ : S₂ ⟶ S₁` with morphisms `x₂ k : X₂ k ⟶ X₁ (α₂ k)` over `v₂` such that the
pullback of each component of `θ` along `x₂ k` is an isomorphism. Then the restriction of `D` to
`f₂`, along any morphisms `x k : X₂ k ⟶ X (α k)` over `v₂ ≫ v₁`, is in the essential image of
`F.toDescentData f₂`. -/
theorem essImage_toDescentData_pullFunctor_obj_of_hom
    (w₁ : ∀ k, x₁ k ≫ f (α₁ k) = f₁ k ≫ v₁) (D : F.DescentData f) {D₁ : F.DescentData f₁}
    (hD₁ : (F.toDescentData f₁).essImage D₁) (θ : D₁ ⟶ (pullFunctor F w₁).obj D)
    (w₂ : ∀ k, x₂ k ≫ f₁ (α₂ k) = f₂ k ≫ v₂)
    (hθ : ∀ k, IsIso ((F.map (x₂ k).op.toLoc).toFunctor.map (θ.hom (α₂ k))))
    (hv : v₂ ≫ v₁ = v) (w : ∀ k, x k ≫ f (α k) = f₂ k ≫ v) :
    (F.toDescentData f₂).essImage ((pullFunctor F w).obj D) := by
  have (k : ι₂) : IsIso (((pullFunctor F w₂).map θ).hom k) := by
    rw [pullFunctor_map_hom]
    exact hθ k
  have : IsIso ((pullFunctor F w₂).map θ) := isIso_of_isIso_hom _
  exact Functor.essImage.ofIso
    (asIso ((pullFunctor F w₂).map θ) ≪≫ (pullFunctorCompIso F w₁ w₂ v hv fun _ ↦ rfl).app D ≪≫
      (pullFunctorIso F _ w).app D)
    (essImage_toDescentData_pullFunctor_obj w₂ hD₁)

end CategoryTheory.Pseudofunctor.DescentData
