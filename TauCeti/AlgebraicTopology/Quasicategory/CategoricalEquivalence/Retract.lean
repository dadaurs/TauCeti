/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Retracts of categorical equivalences

A functor `f` is a categorical equivalence if its composite with a functor which admits a section is
one.

## Main results

* `SSet.QCat.IsCategoricalEquivalence.of_comp_of_section`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.2.5.2 and Proposition 2.2.5.8.
-/

public section

universe u

open CategoryTheory

namespace SSet.QCat.IsCategoricalEquivalence

/-- If `r` has a section and `r ≫ f` is a categorical equivalence, then so is `f`, a retract of
`r ≫ f`. -/
theorem of_comp_of_section {X Y Z : QCat.{u}} {s : X ⟶ Y} {r : Y ⟶ X} (h : s ≫ r = 𝟙 X)
    {f : X ⟶ Z} (hf : IsCategoricalEquivalence (r ≫ f)) : IsCategoricalEquivalence f := by
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  let η : 𝟙 Y ≅ (r ≫ f) ≫ e.inv := e.unit ≪≫ eqToIso (by rw [he])
  let ε : e.inv ≫ r ≫ f ≅ 𝟙 Z := eqToIso (by rw [he]) ≪≫ e.counit
  refine (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit (g := e.inv ≫ r) (?_ : 𝟙 X ≅ f ≫ e.inv ≫ r)
      (eqToIso (Category.assoc _ _ _) ≪≫ ε), rfl⟩
  -- The two category structures on `QCat` have the same composition of maps by definition.
  have h₁ : 𝟙 X = s ≫ 𝟙 Y ≫ r := h.symm
  have h₂ : s ≫ ((r ≫ f) ≫ e.inv) ≫ r = f ≫ e.inv ≫ r :=
    congrArg (fun t : X ⟶ X ↦ t ≫ f ≫ e.inv ≫ r) h
  exact eqToIso h₁ ≪≫ Bicategory.whiskerLeftIso s (Bicategory.whiskerRightIso η r) ≪≫ eqToIso h₂

end SSet.QCat.IsCategoricalEquivalence
