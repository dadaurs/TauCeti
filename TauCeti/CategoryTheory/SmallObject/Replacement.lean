/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.Accessible
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.IsConnected

/-!
# Functorial replacements by objects with the extension property

Let `I` be a small class of morphisms that permits the small object argument for the cardinal `κ`,
in a category with a terminal object. The small object argument, applied to the morphisms to the
terminal object, gives a functor `SmallObject.replacement I κ`. Its values have the extension
property for the morphisms in `I`, and the unit `X ⟶ (replacement I κ).obj X` has the left lifting
property against all morphisms against which `I` lifts. The functor preserves `κ`-filtered colimits
if the morphisms in `I` are morphisms between `κ`-presentable objects.

## Main definitions

* `CategoryTheory.SmallObject.replacement`: the functor.
* `CategoryTheory.SmallObject.toReplacement`: the unit.

## Main results

* `CategoryTheory.SmallObject.exists_extension_replacement`: the extension property.
* `CategoryTheory.SmallObject.llp_rlp_toReplacement_app`: the lifting property.
* `CategoryTheory.SmallObject.preservesColimitsOfShape_replacement`: preservation of filtered
  colimits.
-/

public section

universe w v u

namespace CategoryTheory.SmallObject

open Category Limits

variable {C : Type u} [Category.{v} C] [HasTerminal C]

/-- The functor that sends an object to the morphism to the terminal object. -/
@[expose, simps! obj_hom map_left]
noncomputable def toTerminal (C : Type u) [Category.{v} C] [HasTerminal C] : C ⥤ Arrow C where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)

lemma preservesColimitsOfShape_toTerminal (K : Type*) [Category* K] [IsConnected K]
    [HasColimitsOfShape K C] : PreservesColimitsOfShape K (toTerminal C) where
  preservesColimit {F} := ⟨fun {c} hc ↦ ⟨by
    refine Comma.fstSndJointlyReflectColimit (F := F ⋙ toTerminal C) hc ?_
    exact isColimitConstCocone K (⊤_ C)⟩⟩

variable (I : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [I.IsCardinalForSmallObjectArgument κ]

/-- The functorial replacement of objects by objects with the extension property for the morphisms
in `I`. -/
@[expose]
noncomputable def replacement : C ⥤ C :=
  toTerminal C ⋙ iteration I κ ⋙ Arrow.leftFunc

/-- The unit of the functorial replacement. -/
@[expose]
noncomputable def toReplacement : 𝟭 C ⟶ replacement I κ :=
  Functor.whiskerRight (Functor.whiskerLeft (toTerminal C) (ιIteration I κ)) Arrow.leftFunc

/-- The unit of the replacement lifts against all morphisms against which `I` lifts. -/
lemma llp_rlp_toReplacement_app (X : C) : I.rlp.llp ((toReplacement I κ).app X) :=
  llp_rlp_ιObj I κ (terminal.from X)

/-- The values of the replacement have the extension property for the morphisms in `I`. -/
lemma exists_extension_replacement (X : C) {A B : C} (i : A ⟶ B) (hi : I i)
    (f : A ⟶ (replacement I κ).obj X) : ∃ g : B ⟶ (replacement I κ).obj X, i ≫ g = f := by
  have : HasLiftingProperty i (πObj I κ (terminal.from X)) :=
    rlp_πObj I κ (terminal.from X) i hi
  let f' : A ⟶ obj I κ (terminal.from X) := f
  have sq : CommSq f' i (πObj I κ (terminal.from X)) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **The functorial replacement preserves `κ`-filtered colimits** if the morphisms in `I` are
morphisms between `κ`-presentable objects. -/
theorem preservesColimitsOfShape_replacement (K : Type*) [Category* K] [EssentiallySmall.{w} K]
    [IsCardinalFiltered K κ] [HasColimitsOfShape K C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ) :
    PreservesColimitsOfShape K (replacement I κ) := by
  have := isFiltered_of_isCardinalFiltered K κ
  have := IsFiltered.isConnected K
  have := preservesColimitsOfShape_iteration I κ K hI
  have := preservesColimitsOfShape_toTerminal (C := C) K
  have : PreservesColimitsOfShape K (Arrow.leftFunc : Arrow C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape K (Comma.fst _ _))
  exact inferInstanceAs (PreservesColimitsOfShape K (_ ⋙ _ ⋙ _))

end CategoryTheory.SmallObject
