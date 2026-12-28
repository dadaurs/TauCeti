/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Weak
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.CategoryTheory.Category.Pointed.ProductDiagram
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FunctorCategory
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Pi

/-!
# The nerve of the commutative monoid of a category with finite products

Let `C` be a category with finite products. The nerves of the categories of product diagrams
form a functor from finite pointed sets to quasicategories. Its value at `⟨n⟩` is equivalent to
`N(C) ^ n`, and the functors of several variables given by maps of finite pointed sets are products.

## Main definitions

* `CategoryTheory.nerve.piIso C S`: the nerve of `C ^ S` is the product of the nerves.
* `CategoryTheory.nerve.opOpIso C`: the isomorphism `N(C) ≅ N(Cᵒᵖ)ᵒᵖ`.
* `TauCeti.FinPointed.productMonoid C`: the functor `⟨n⟩ ↦ N(ProductDiagram C n)`.
* `TauCeti.nerveProduct C S`: the product as a functor `N(C) ^ S ⟶ N(C)`.

## Main results

* `SSet.EquivalentFunctors.nerveMap`: isomorphic functors have equivalent nerves.
* `TauCeti.FinPointed.productMonoid.isCatEquiv_components`
* `TauCeti.FinPointed.productMonoid.equivalentFunctors_operation`

## References

* J. Lurie, *Higher Algebra*, §2.4.1.
-/

public section

universe v u

open CategoryTheory Opposite Simplicial SSet

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Isomorphic functors have equivalent nerves. -/
lemma SSet.EquivalentFunctors.nerveMap {F G : C ⥤ D} (e : F ≅ G) :
    EquivalentFunctors (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap G) := by
  have h (F : C ⥤ D) : (TauCeti.nerveFunctorCategoryToIhom C D).app (op ⦋0⦌) (nerveEquiv.symm F) =
      (ihomObj₀Equiv _ _).symm (CategoryTheory.nerveMap F) := by
    refine (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F).trans ?_
    exact (ihomObj₀Equiv_symm_eq_unitHomEquiv (CategoryTheory.nerveMap F)).symm
  exact ⟨(eqToIso (congrArg HomotopyCategory.mk (h F))).symm ≪≫
    (mapHomotopyCategory (TauCeti.nerveFunctorCategoryToIhom C D)).mapIso
      e.toNerveHomotopyCategory ≪≫ eqToIso (congrArg HomotopyCategory.mk (h G))⟩

/-- The nerve of an equivalence is a categorical equivalence. -/
lemma CategoryTheory.nerve.isCatEquiv_nerveMap (F : C ⥤ D) [F.IsEquivalence] :
    IsCatEquiv (nerveMap F) :=
  QCat.isCategoricalEquivalence_of_equivalentFunctors (nerveMap F.inv)
    (.nerveMap F.asEquivalence.unitIso.symm) (.nerveMap F.asEquivalence.counitIso)

namespace CategoryTheory.nerve

variable (C)

/-- The nerve of a category of families is the product of the nerves. -/
@[expose]
def piIso (S : Type) : nerve (S → C) ≅ piObj fun _ : S ↦ nerve C where
  hom := piObj.lift fun i ↦ nerveMap (Pi.eval (fun _ : S ↦ C) i)
  inv := { app n := ↾fun x ↦ Functor.pi' x, naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n x
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  inv_hom_id := by
    refine piObj.hom_ext fun i ↦ ?_
    ext n x
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- A category and its double opposite have the same nerve. -/
@[expose]
noncomputable def opOpIso : nerve C ≅ (nerve Cᵒᵖ).op where
  hom := nerveMap (opOp C) ≫ (opIso Cᵒᵖ).hom
  inv := (opIso Cᵒᵖ).inv ≫ nerveMap (unopUnop C)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  inv_hom_id := by
    have h : nerveMap (unopUnop C) ≫ nerveMap (opOp C) = 𝟙 _ := rfl
    rw [Category.assoc, reassoc_of% h, Iso.inv_hom_id]

variable {C}

/-- The isomorphism `N(C) ≅ N(Cᵒᵖ)ᵒᵖ` is the identity on objects. -/
lemma opOpIso_hom_app_nerveEquiv_symm (x : C) :
    (opOpIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm x) =
      (opObjEquiv (X := nerve Cᵒᵖ) (n := op ⦋0⦌)).symm (nerveEquiv.symm (op x)) :=
  (congrArg _ ((opOp C).mapComposableArrows_obj_mk₀ x)).trans
    (opIso_hom_app_nerveEquiv_symm Cᵒᵖ (op (op x)))

/-- The isomorphism `N(C) ≅ N(Cᵒᵖ)ᵒᵖ` is natural in `C`. -/
lemma opOpIso_hom_naturality (F : C ⥤ D) :
    nerveMap F ≫ (opOpIso D).hom = (opOpIso C).hom ≫ opFunctor.map (nerveMap F.op) := by
  have h := opIso_hom_naturality F.op
  have h' : nerveMap F ≫ nerveMap (opOp D) = nerveMap (opOp C) ≫ nerveMap F.op.op := rfl
  rw [opOpIso, opOpIso, reassoc_of% h', h, Category.assoc]

end CategoryTheory.nerve

namespace TauCeti

variable (C) in
/-- The product of a finite family, as a functor of nerves. -/
@[expose]
noncomputable def nerveProduct [Limits.HasFiniteProducts C] (S : Type) [Finite S] :
    (piObj fun _ : S ↦ nerve C) ⟶ nerve C :=
  (nerve.piIso C S).inv ≫ nerveMap (productFunctor C S)

/-- The restriction of the product to a family of functors. -/
lemma lift_nerveProduct [Limits.HasFiniteProducts C] {S : Type} [Finite S] {E : Type u}
    [Category.{v} E]
    (F : S → E ⥤ C) : piObj.lift (fun i ↦ nerveMap (F i)) ≫ nerveProduct C S =
      nerveMap (Functor.pi' F ⋙ productFunctor C S) := rfl

/-- The value of the product at a family of objects. -/
lemma nerveProduct_app_nerveEquiv_symm [Limits.HasFiniteProducts C] {S : Type} [Finite S]
    (T : S → C) : (nerveProduct C S).app (op ⦋0⦌) (fun i ↦ nerveEquiv.symm (T i)) =
      nerveEquiv.symm (∏ᶜ T) :=
  ComposableArrows.ext₀ rfl

namespace FinPointed

variable (C : Type (max u v)) [Category.{v} C]

/-- **The commutative monoid of a category**, as a functor from finite pointed sets to
quasicategories. -/
@[expose, simps]
def productMonoid : FinPointed.{max u v} ⥤ SSet.{max u v} where
  obj n := nerve (ProductDiagram C n)
  map β := nerveMap (ProductDiagram.pushforward C β)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace productMonoid

instance (n : FinPointed.{max u v}) : ((productMonoid C).obj n).Quasicategory :=
  inferInstanceAs (nerve (ProductDiagram C n)).Quasicategory

/-- The equivalence between product diagrams on `⟨1⟩` and objects of `C`. -/
@[expose]
def evalOne : (productMonoid C).obj (.mk 1) ⟶ nerve C :=
  nerveMap (ProductDiagram.evalOne C)

variable [Limits.HasFiniteProducts C]

/-- The Segal condition. -/
theorem isCatEquiv_components (n : FinPointed.{max u v}) :
    IsCatEquiv (piObj.lift fun i ↦ (productMonoid C).map (ρ (n := n) i) ≫ evalOne C) := by
  refine (isCatEquiv_iff_of_comm_iso (Iso.refl _) (nerve.piIso C (Fin n.len)) ?_).1
    (nerve.isCatEquiv_nerveMap (ProductDiagram.components C n))
  rfl

/-- **The operations are products.** -/
theorem equivalentFunctors_operation {m n : FinPointed.{max u v}} (β : m ⟶ n) (l : Fin n.len) :
    EquivalentFunctors ((productMonoid C).map β ≫ (productMonoid C).map (ρ l) ≫ evalOne C)
      (piObj.lift (fun i : {i : Fin m.len // β.toFun i.succ = l.succ} ↦
        (productMonoid C).map (ρ i.val) ≫ evalOne C) ≫ nerveProduct C _) := by
  obtain ⟨e⟩ := ProductDiagram.nonempty_iso_pushforward C β l
  exact .nerveMap e

end productMonoid

end FinPointed

end TauCeti

end
