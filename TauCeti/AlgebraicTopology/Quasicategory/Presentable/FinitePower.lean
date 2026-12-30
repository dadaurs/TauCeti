/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryPointwise
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete

/-!
# Finite powers of an accessible quasicategory

Let `C` be a `κ`-accessible quasicategory with small colimits, for an uncountable regular cardinal
`κ`. Then the finite powers `C^n` are `κ`-accessible with `κ`-small colimits, and an object of `C^n`
is `κ`-compact exactly when its components are. We deduce this from the case of functor categories,
since `C^n` is the quasicategory of functors from a finite set to `C`.

## Main results

* `SSet.isCardinalAccessible_pi`: finite powers are `κ`-accessible.
* `SSet.hasCardinalSmallColimits_pi`: they have `κ`-small colimits.
* `SSet.isCardinalCompact_pi_iff`: compact objects are detected componentwise.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.3.5.15 and Lemma 5.4.7.2.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Opposite
  Simplicial

namespace SSet

section Pi

variable (n : ℕ) (C : SSet.{u})

/-- The set with `n` elements. -/
private abbrev points : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))

/-- The evaluation of a family of objects at an index. -/
private noncomputable def evalPi : points n ⊗ (∏ᶜ fun _ : Fin n ↦ C) ⟶ C where
  app m := ↾fun x ↦ (Pi.π (fun _ : Fin n ↦ C) x.1.down).app m x.2
  naturality m m' f := by
    ext ⟨⟨j⟩, x⟩
    exact NatTrans.naturality_apply (Pi.π (fun _ : Fin n ↦ C) j) f x

/-- Functors from a set with `n` elements are families of `n` objects. -/
private noncomputable def toPi : (ihom (points n)).obj C ⟶ ∏ᶜ fun _ : Fin n ↦ C :=
  Pi.lift fun j ↦ evalAt (ULift.up j : (points n) _⦋0⦌) C

private instance : IsIso (toPi n C) := by
  refine ⟨curry (evalPi n C), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    ext m ⟨⟨j⟩, F⟩
    have h : toPi n C ≫ Pi.π (fun _ : Fin n ↦ C) j = evalAt (ULift.up j : (points n) _⦋0⦌) C :=
      limit.lift_π _ _
    rw [evalAt_eq, ← uncurry_id_eq_ev] at h
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h m) F
    exact h'
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    have h : toPi n C ≫ Pi.π (fun _ : Fin n ↦ C) j = evalAt (ULift.up j : (points n) _⦋0⦌) C :=
      limit.lift_π _ _
    rw [Category.assoc, h, curry_evalAt, Category.id_comp]
    rfl

end Pi

variable {C : SSet.{w + 1}} [C.Quasicategory] {κ : Cardinal.{w}} [IsCardinalAccessible C κ]
  [HasColimitsOfSize.{w, w + 1} C]

variable (n : ℕ)

/-- The comparison of families with functors, as an isomorphism of quasicategories. -/
private noncomputable def toPiIso (C : SSet.{u}) [C.Quasicategory] :
    (⟨(ihom (points n)).obj C, inferInstance⟩ : QCat.{u}) ≅
      ⟨∏ᶜ fun _ : Fin n ↦ C, inferInstance⟩ where
  hom := ObjectProperty.homMk (toPi n C)
  inv := ObjectProperty.homMk (inv (toPi n C))
  hom_inv_id := ObjectProperty.hom_ext _ (IsIso.hom_inv_id (toPi n C))
  inv_hom_id := ObjectProperty.hom_ext _ (IsIso.inv_hom_id (toPi n C))

private lemma isCategoricalEquivalence_toPi (C : SSet.{u}) [C.Quasicategory] :
    QCat.IsCategoricalEquivalence (toPiIso n C).hom := .of_isIso _

private lemma hasCardinalLT_points (hκ : Cardinal.aleph0 ≤ κ) :
    HasCardinalLT (points.{w + 1} n).N κ := by
  refine (hasCardinalLT_iff_of_equiv (constNEquiv _) _).2 ?_
  exact hasCardinalLT_of_finite _ _ hκ

/-- **Finite powers of `κ`-accessible quasicategories are `κ`-accessible.** -/
theorem isCardinalAccessible_pi (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    IsCardinalAccessible (∏ᶜ fun _ : Fin n ↦ C) κ :=
  ((isCategoricalEquivalence_toPi n C).isCardinalAccessible_iff κ).1
    (isCardinalAccessible_ihom hκ hκ' (hasCardinalLT_points n hκ'.le))

omit [IsCardinalAccessible C κ] in
/-- Finite powers of a quasicategory with small colimits have `κ`-small colimits. -/
theorem hasCardinalSmallColimits_pi : (∏ᶜ fun _ : Fin n ↦ C).HasCardinalSmallColimits κ :=
  have : ((ihom (points n)).obj C).HasCardinalSmallColimits κ :=
    HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} _ κ
  (QCat.IsCategoricalEquivalence.of_isIso (toPiIso n C).inv).hasCardinalSmallColimits

/-- **The compact objects of a finite power** are the families of compact objects. -/
theorem isCardinalCompact_pi_iff (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (x : (∏ᶜ fun _ : Fin n ↦ C) _⦋0⦌) :
    IsCardinalCompact x κ ↔
      ∀ j, IsCardinalCompact ((Pi.π (fun _ : Fin n ↦ C) j).app _ x) κ := by
  obtain ⟨F, rfl⟩ : ∃ F, (toPi n C).app _ F = x :=
    ⟨(inv (toPi n C)).app _ x, by rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]; rfl⟩
  have h (j) : (Pi.π (fun _ : Fin n ↦ C) j).app _ ((toPi n C).app _ F) =
      (evalAt (ULift.up j : (points n) _⦋0⦌) C).app _ F := by
    rw [← NatTrans.comp_app_apply]
    have h : toPi n C ≫ Pi.π (fun _ : Fin n ↦ C) j = evalAt (ULift.up j : (points n) _⦋0⦌) C :=
      limit.lift_π _ _
    rw [h]
  refine ((isCategoricalEquivalence_toPi n C).isCardinalCompact_iff F κ).trans
    ((isCardinalCompact_ihom_iff hκ hκ' (hasCardinalLT_points n hκ'.le) F).trans ?_)
  simp only [h]
  exact ⟨fun H j ↦ H _, fun H ⟨j⟩ ↦ H j⟩

end SSet
