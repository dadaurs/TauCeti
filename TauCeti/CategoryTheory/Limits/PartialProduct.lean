/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import TauCeti.CategoryTheory.Category.Pointed.ProductDiagram

/-!
# Products in which one factor varies

Let `C` be a category with finite products, `S` a finite set, `R` a family of objects indexed by `S`
and `i ∈ S`. We consider the functor which sends an object `T` to the product of the family `R` with
its member at `i` replaced by `T`, and show that its projection to `T` is a cartesian natural
transformation.

## Main definitions

* `TauCeti.partialProduct R i`: the functor `T ↦ ∏ j, T j`, where `T i = T` and `T j = R j` for
  `j ≠ i`.
* `TauCeti.partialProductπ R i`: its projection to the identity.

## Main results

* `TauCeti.equifibered_partialProductπ`: the naturality squares of the projection are pullbacks.

## References

* J. Lurie, *Higher Topos Theory*, §6.1.1.
-/

public section

universe v u

open CategoryTheory Limits

namespace TauCeti

variable {C : Type u} [Category.{v} C] {S : Type} [HasFiniteProducts C] [Finite S]

/-- The projection from the product of a family of functors to a member of the family. -/
@[expose, simps]
noncomputable def productFunctorπ (F : S → C ⥤ C) (i : S) :
    Functor.pi' F ⋙ productFunctor C S ⟶ F i where
  app T := Pi.π (fun j ↦ (F j).obj T) i
  naturality _ _ _ := Limits.Pi.map_π _ i

/-- Suppose that every functor `F j` with `j ≠ i` takes all morphisms to isomorphisms. Then the
projection from the product of the family `F` to `F i` is cartesian. -/
theorem equifibered_productFunctorπ (F : S → C ⥤ C) (i : S)
    (hF : ∀ j, j ≠ i → ∀ ⦃T T' : C⦄ (f : T ⟶ T'), IsIso ((F j).map f)) :
    NatTrans.Equifibered (productFunctorπ F i) := by
  intro T T' f
  have h (s : PullbackCone ((productFunctorπ F i).app T') ((F i).map f)) (j : S) :
      ∃ t : s.pt ⟶ (F j).obj T, t ≫ (F j).map f = s.fst ≫ Pi.π (fun j ↦ (F j).obj T') j ∧
        (j = i → HEq t s.snd) := by
    by_cases h : j = i
    · subst h
      exact ⟨s.snd, s.condition.symm, fun _ ↦ HEq.rfl⟩
    · have := hF j h f
      exact ⟨(s.fst ≫ Pi.π (fun j ↦ (F j).obj T') j) ≫ inv ((F j).map f), by simp,
        fun h' ↦ (h h').elim⟩
  choose t ht ht' using h
  refine IsPullback.of_isLimit' ⟨(productFunctorπ F i).naturality f⟩
    (PullbackCone.IsLimit.mk _ (fun s ↦ Pi.lift (t s)) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s m hm hm' ↦ ?_)
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.map_π _ j)).trans ?_)
    rw [Pi.lift_comp_π_assoc]
    exact ht s j
  · exact (Pi.lift_comp_π _ i).trans (eq_of_heq (ht' s i rfl))
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Pi.lift_comp_π]
    by_cases h : j = i
    · subst h
      exact hm'.trans (eq_of_heq (ht' s j rfl)).symm
    · have := hF j h f
      rw [← cancel_mono ((F j).map f), ht, ← hm]
      refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (m ≫ ·) (Limits.Pi.map_π (fun j ↦ (F j).map f) j).symm

variable [DecidableEq S]

omit [HasFiniteProducts C] [Finite S] in
/-- The family of functors which is the identity at `i` and constant with value `R j` at the other
elements `j`. -/
@[expose]
def updateConst (R : S → C) (i : S) : S → C ⥤ C :=
  Function.update (fun j ↦ (Functor.const C).obj (R j)) i (𝟭 C)

omit [HasFiniteProducts C] [Finite S] in
lemma updateConst_self (R : S → C) (i : S) : updateConst R i i = 𝟭 C :=
  Function.update_self _ _ _

omit [HasFiniteProducts C] [Finite S] in
lemma updateConst_of_ne (R : S → C) {i j : S} (h : j ≠ i) :
    updateConst R i j = (Functor.const C).obj (R j) :=
  Function.update_of_ne h _ _

/-- The functor which sends an object `T` to the product of the family `R` with its member at `i`
replaced by `T`. -/
@[expose]
noncomputable def partialProduct (R : S → C) (i : S) : C ⥤ C :=
  Functor.pi' (updateConst R i) ⋙ productFunctor C S

/-- The projection from the product to the factor that varies. -/
noncomputable def partialProductπ (R : S → C) (i : S) : partialProduct R i ⟶ 𝟭 C :=
  productFunctorπ (updateConst R i) i ≫ eqToHom (updateConst_self R i)

/-- **The projection from a product to the factor that varies is cartesian.** -/
theorem equifibered_partialProductπ (R : S → C) (i : S) :
    NatTrans.Equifibered (partialProductπ R i) := by
  refine (equifibered_productFunctorπ _ i fun j h T T' f ↦ ?_).comp
      (.of_isIso (eqToHom (updateConst_self R i)))
  rw [updateConst_of_ne R h]
  exact inferInstanceAs (IsIso (𝟙 (R j)))

end TauCeti

end
