/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Maps between the total spaces of left fibrations classified by `smallSpaces`

Let `ψ : L ⟶ smallSpaces` and `f : K ⟶ L`, and let `φ = f ≫ ψ`. The left fibration classified by `φ`
is the pullback of the one classified by `ψ`, by the map `SSet.smallSpaces.totalMap f ψ h` which
applies `f` to the base and keeps the names of simplices. The pullback of a left fibration to its
own total space has a tautological section `SSet.smallSpaces.tautologicalSection`.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.smallSpaces

variable {K L T : SSet.{w + 1}}

/-- The names of the simplices of a left fibration classified by a map to `smallSpaces`. -/
abbrev name (φ : K ⟶ smallSpaces.{w}) : ((fibration φ).total : SSet) ⟶ spaceNames.{w} :=
  (fibration φ).total.ι ≫ snd _ _

/-- A map to the total space is determined by its projection and by the names. -/
lemma total_hom_ext {φ : K ⟶ smallSpaces.{w}} {f g : T ⟶ (fibration φ).total}
    (h₁ : f ≫ (fibration φ).proj = g ≫ (fibration φ).proj) (h₂ : f ≫ name φ = g ≫ name φ) :
    f = g := by
  rw [← cancel_mono (fibration φ).total.ι]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) (by simpa using h₂)

/-- A simplex over `f k` in the left fibration classified by `ψ` is a simplex over `k` in the one
classified by `f ≫ ψ`. -/
lemma mem_total_iff_of_comp (f : K ⟶ L) (ψ : L ⟶ smallSpaces.{w}) {φ : K ⟶ smallSpaces.{w}}
    (h : f ≫ ψ = φ) {n : SimplexCategoryᵒᵖ} (k : K.obj n) (x : spaceNames.{w}.obj n) :
    ((k, x) : (K ⊗ spaceNames.{w} : SSet).obj n) ∈ (fibration φ).total.obj n ↔
      ((f.app n k, x) : (L ⊗ spaceNames.{w} : SSet).obj n) ∈ (fibration ψ).total.obj n := by
  subst h
  exact Iff.rfl

/-- The map from the total space of the left fibration classified by `f ≫ ψ` to the total space of
the one classified by `ψ`. -/
@[expose]
def totalMap (f : K ⟶ L) (ψ : L ⟶ smallSpaces.{w}) {φ : K ⟶ smallSpaces.{w}} (h : f ≫ ψ = φ) :
    ((fibration φ).total : SSet) ⟶ (fibration ψ).total where
  app n := ↾fun x ↦ ⟨(f.app n x.val.1, x.val.2), (mem_total_iff_of_comp f ψ h _ _).1 x.property⟩
  naturality m n g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply f g x.val.1
    · rfl

@[reassoc (attr := simp)]
lemma totalMap_name (f : K ⟶ L) (ψ : L ⟶ smallSpaces.{w}) {φ : K ⟶ smallSpaces.{w}}
    (h : f ≫ ψ = φ) : totalMap f ψ h ≫ name ψ = name φ := rfl

/-- The left fibration classified by `f ≫ ψ` is the pullback of the one classified by `ψ`. -/
lemma isPullback_totalMap (f : K ⟶ L) (ψ : L ⟶ smallSpaces.{w}) {φ : K ⟶ smallSpaces.{w}}
    (h : f ≫ ψ = φ) : IsPullback (totalMap f ψ h) (fibration φ).proj (fibration ψ).proj f := by
  refine .of_forall_isPullback_app fun n ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun x y ⟨h₁, h₂⟩ ↦ Subtype.ext (Prod.ext h₂ (congrArg (fun x ↦ x.val.2) h₁)),
      fun x k hxk ↦ ?_⟩
  have hk : f.app n k = x.val.1 := hxk.symm
  refine ⟨⟨(k, x.val.2), (mem_total_iff_of_comp f ψ h _ _).2 ?_⟩, Subtype.ext (Prod.ext hk rfl),
    rfl⟩
  rw [hk]
  exact x.property

@[reassoc]
lemma totalMap_proj (f : K ⟶ L) (ψ : L ⟶ smallSpaces.{w}) {φ : K ⟶ smallSpaces.{w}}
    (h : f ≫ ψ = φ) : totalMap f ψ h ≫ (fibration ψ).proj = (fibration φ).proj ≫ f :=
  (isPullback_totalMap f ψ h).w

/-- The section of the pullback of a left fibration to its own total space. -/
@[expose]
def tautologicalSection (φ : K ⟶ smallSpaces.{w}) :
    ((fibration φ).total : SSet) ⟶ (fibration ((fibration φ).proj ≫ φ)).total where
  app _ := ↾fun x ↦ ⟨(x, x.val.2), x.property⟩
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma tautologicalSection_proj (φ : K ⟶ smallSpaces.{w}) :
    tautologicalSection φ ≫ (fibration ((fibration φ).proj ≫ φ)).proj = 𝟙 _ := rfl

@[reassoc (attr := simp)]
lemma tautologicalSection_name (φ : K ⟶ smallSpaces.{w}) :
    tautologicalSection φ ≫ name ((fibration φ).proj ≫ φ) = name φ := rfl

end SSet.smallSpaces
