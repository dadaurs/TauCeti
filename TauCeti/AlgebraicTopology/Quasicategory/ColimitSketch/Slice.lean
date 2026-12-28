/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes

/-!
# Colimits in one variable

A functor `f : ∏ A j ⟶ D` of several variables preserves the distinguished cocones of the product
sketch exactly when, for every index `j` and every choice `x` of objects for the other variables,
the functor `f(x₁, …, -, …, xₙ) : A j ⟶ D` preserves the distinguished cocones of the `j`-th factor.

## Main definitions

* `SSet.piObj.slice j x : A j ⟶ ∏ A j`: the inclusion of the `j`-th factor at `x`.

## Main results

* `SSet.ColimitSketch.isContinuous_pi_iff`: the description of continuous functors.
* `SSet.ColimitSketch.isContinuous_slice_update`: continuity in one variable is preserved by
  colimits in another variable.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {J : Type} [DecidableEq J] {A : J → SSet.{u}}

/-- The inclusion of the `j`-th factor of a product at the vertices `x` of the other factors. -/
def piObj.slice (j : J) (x : ∀ j, A j _⦋0⦌) : A j ⟶ piObj A :=
  lift fun j' ↦ if h : j = j' then eqToHom (congrArg A h) else const (x j')

@[reassoc (attr := simp)]
lemma piObj.slice_proj_self (j : J) (x : ∀ j, A j _⦋0⦌) : slice j x ≫ proj A j = 𝟙 _ :=
  (dite_eq_left rfl).trans rfl

lemma piObj.slice_proj_of_ne {j j' : J} (h : j ≠ j') (x : ∀ j, A j _⦋0⦌) :
    slice j x ≫ proj A j' = const (x j') :=
  dite_eq_right h

/-- The inclusion of the `j`-th factor only depends on the vertices of the other factors. -/
lemma piObj.slice_congr {j : J} {x y : ∀ j, A j _⦋0⦌} (h : ∀ j', j ≠ j' → x j' = y j') :
    slice j x = slice j y := by
  refine piObj.hom_ext fun j' ↦ ?_
  by_cases hj : j = j'
  · subst hj
    rw [slice_proj_self, slice_proj_self]
  · rw [slice_proj_of_ne hj, slice_proj_of_ne hj, h j' hj]

/-- The inclusion of the `j`-th factor is natural. -/
@[reassoc]
lemma piObj.slice_map {B : J → SSet.{u}} (f : ∀ j, A j ⟶ B j) (j : J) (x : ∀ j, A j _⦋0⦌) :
    slice j x ≫ piObj.map f = f j ≫ slice j fun j ↦ (f j).app _ (x j) := by
  refine piObj.hom_ext fun j' ↦ ?_
  rw [Category.assoc, lift_proj, Category.assoc, ← Category.assoc]
  by_cases hj : j = j'
  · subst hj
    rw [slice_proj_self, slice_proj_self, Category.id_comp, Category.comp_id]
  · rw [slice_proj_of_ne hj, slice_proj_of_ne hj, const_comp, comp_const]

/-- The inclusion of two factors of a product at the vertices `x` of the other factors. -/
def piObj.slice₂ (j a : J) (x : ∀ j, A j _⦋0⦌) : A j ⊗ A a ⟶ piObj A :=
  lift fun j' ↦ if h : j = j' then fst _ _ ≫ eqToHom (congrArg A h) else
    if h : a = j' then snd _ _ ≫ eqToHom (congrArg A h) else const (x j')

lemma piObj.lift_const_slice₂ {j a : J} (x : ∀ j, A j _⦋0⦌) (y : A a _⦋0⦌) :
    CartesianMonoidalCategory.lift (𝟙 _) (const y) ≫ slice₂ j a x =
      slice j (Function.update x a y) := by
  refine piObj.hom_ext fun j' ↦ ?_
  by_cases hj : j = j'
  · subst hj
    rw [slice_proj_self, Category.assoc]
    refine (congrArg (_ ≫ ·) (dite_eq_left rfl)).trans ?_
    rw [eqToHom_refl, Category.comp_id, lift_fst]
  rw [slice_proj_of_ne hj, Category.assoc]
  refine (congrArg (_ ≫ ·) (dite_eq_right hj)).trans ?_
  by_cases ha : a = j'
  · subst ha
    rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id, lift_snd, Function.update_self]
  · rw [dite_eq_right ha, comp_const, Function.update_of_ne (Ne.symm ha)]

lemma piObj.lift_const_slice₂' {j a : J} (h : j ≠ a) (x : ∀ j, A j _⦋0⦌) (y : A j _⦋0⦌) :
    CartesianMonoidalCategory.lift (const y) (𝟙 _) ≫ slice₂ j a x =
      slice a (Function.update x j y) := by
  refine piObj.hom_ext fun j' ↦ ?_
  by_cases hj : j = j'
  · subst hj
    rw [slice_proj_of_ne h.symm, Category.assoc]
    refine (congrArg (_ ≫ ·) (dite_eq_left rfl)).trans ?_
    rw [eqToHom_refl, Category.comp_id, lift_fst, Function.update_self]
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (dite_eq_right hj)).trans ?_
  by_cases ha : a = j'
  · subst ha
    rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id, lift_snd, slice_proj_self]
  · rw [dite_eq_right ha, comp_const, slice_proj_of_ne ha, Function.update_of_ne (Ne.symm hj)]

namespace ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}} {X : J → ColimitSketch K} {D : SSet.{u}}

/-- **Continuity in each variable.** -/
theorem isContinuous_pi_iff (f : piObj (fun j ↦ (X j).carrier) ⟶ D) :
    (ColimitSketch.pi X).IsContinuous f ↔
      ∀ (j) (x : ∀ j, (X j).carrier _⦋0⦌), (X j).IsContinuous (piObj.slice j x ≫ f) := by
  refine ⟨fun h j x i φ hφ ↦ ?_, ?_⟩
  · refine (congrArg IsColimitCocone (Category.assoc φ (piObj.slice j x) f)).mp ?_
    refine h i _ ⟨j, ?_, fun j' hj' ↦ ⟨x j', ?_⟩⟩
    · rwa [Category.assoc, piObj.slice_proj_self, Category.comp_id]
    · rw [Category.assoc, piObj.slice_proj_of_ne hj'.symm, comp_const]
  · rintro h i φ ⟨j, hj, hj'⟩
    have hx (j') : ∃ x : (X j').carrier _⦋0⦌, j' ≠ j → φ ≫ piObj.proj _ j' = const x := by
      by_cases hj'' : j' = j
      · exact ⟨((φ ≫ piObj.proj _ j').app _ (SSet.yonedaEquiv (join.inr (K i) Δ[0]))),
          fun h ↦ (h hj'').elim⟩
      · obtain ⟨x, hx⟩ := hj' j' hj''
        exact ⟨x, fun _ ↦ hx⟩
    choose x hx using hx
    have hφ : (φ ≫ piObj.proj _ j) ≫ piObj.slice j x = φ := piObj.hom_ext fun j' ↦ by
      by_cases hj'' : j = j'
      · subst hj''
        rw [Category.assoc, piObj.slice_proj_self]
        exact Category.comp_id _
      · rw [Category.assoc, piObj.slice_proj_of_ne hj'', comp_const]
        exact (hx j' (Ne.symm hj'')).symm
    have := h j x i _ hj
    exact (congrArg IsColimitCocone ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) hφ))).mp this

/-- Let `f` be a functor of several variables with values in a quasicategory. Suppose that the
object `y` of `A a` is the vertex of a cocone which `f` takes to a colimit cocone for all choices of
the other variables. If `f` is continuous in the variable `j ≠ a` when the variable `a` lies in the
diagram, then this also holds at `y`. -/
theorem isContinuous_slice_update [D.Quasicategory] {j a : J} (hj : j ≠ a)
    (f : piObj (fun j ↦ (X j).carrier) ⟶ D) (x : ∀ j, (X j).carrier _⦋0⦌) {L : SSet.{u}}
    (φ : join L Δ[0] ⟶ (X a).carrier)
    (hφ : ∀ c, IsColimitCocone (φ ≫ piObj.slice a (Function.update x j c) ≫ f))
    (h : ∀ l : L _⦋0⦌, (X j).IsContinuous
      (piObj.slice j (Function.update x a ((join.inl _ _ ≫ φ).app _ l)) ≫ f))
    {y : (X a).carrier _⦋0⦌} (hy : join.inr _ _ ≫ φ = const y) :
    (X j).IsContinuous (piObj.slice j (Function.update x a y) ≫ f) := by
  let H : (X a).carrier ⟶ (ihom (X j).carrier).obj D := curry (piObj.slice₂ j a x ≫ f)
  have hH (z) : ihomObj₀Equiv _ _ (H.app _ z) =
      piObj.slice j (Function.update x a z) ≫ f := by
    rw [ihomObj₀Equiv_app, uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ f) (piObj.lift_const_slice₂ x z)
  have hH' (c) : H ≫ evalAt c D = piObj.slice a (Function.update x j c) ≫ f := by
    rw [curry_evalAt, ← Category.assoc]
    exact congrArg (· ≫ f) (piObj.lift_const_slice₂' hj x c)
  rw [← hH]
  refine isContinuous_of_isColimitCocone (φ ≫ H) (fun c ↦ ?_) (fun l ↦ ?_)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) hy).trans (const_comp _ _)))
  · rw [Category.assoc, hH']
    exact hφ c
  · rw [← Category.assoc, NatTrans.comp_app_apply, hH]
    exact h l

end ColimitSketch

end SSet

end
