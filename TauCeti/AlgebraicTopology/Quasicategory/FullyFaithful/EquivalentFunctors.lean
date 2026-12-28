/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence

/-!
# Functors to a quasicategory and fully faithful functors

Let `k : Y ⟶ Z` be a fully faithful functor of quasicategories. Functors to `Y` are equivalent as
soon as their composites with `k` are, and a functor to `Z` factors through `k`, up to equivalence,
if its values lie in the essential image of `k`. We also show that currying preserves and reflects
equivalence of functors.

## Main results

* `SSet.EquivalentFunctors.of_comp_fullyFaithful`
* `SSet.exists_equivalentFunctors_comp`
* `SSet.equivalentFunctors_curry_iff`
* `SSet.EquivalentFunctors.whiskerLeft_comp`, `SSet.EquivalentFunctors.whiskerRight_comp`

## References

* J. Lurie, *Higher Topos Theory*, Section 1.2.10.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

variable {X Y Z : SSet.{u}}

private lemma nonempty_iso_of_app_eq (F : X ⟶ Y) {a a' : X _⦋0⦌} {b b' : Y _⦋0⦌}
    (h : F.app _ a = b) (h' : F.app _ a' = b') (e : Nonempty (mk a ≅ mk a')) :
    Nonempty (mk b ≅ mk b') := by
  subst h h'
  exact e.map (mapHomotopyCategory F).mapIso

/-- Currying preserves and reflects equivalence of functors. -/
theorem equivalentFunctors_curry_iff {f g : X ⊗ Y ⟶ Z} :
    EquivalentFunctors (curry f) (curry g) ↔ EquivalentFunctors f g := by
  have key (φ : X ⊗ Y ⟶ Z) : (ihomCurryIso X Y Z).hom.app _ ((ihomObj₀Equiv _ _).symm φ) =
      (ihomObj₀Equiv _ _).symm (curry φ) := by
    rw [Equiv.eq_symm_apply, ihomCurryIso_hom, ihomObj₀Equiv_ihomCurry_app, Equiv.apply_symm_apply]
  have key' (φ : X ⊗ Y ⟶ Z) : (ihomCurryIso X Y Z).inv.app _ ((ihomObj₀Equiv _ _).symm (curry φ)) =
      (ihomObj₀Equiv _ _).symm φ := by
    rw [← key, ← NatTrans.comp_app_apply, Iso.hom_inv_id]
    rfl
  exact ⟨nonempty_iso_of_app_eq _ (key' f) (key' g), nonempty_iso_of_app_eq _ (key f) (key g)⟩

/-- Equivalent functors may be substituted in the second variable of a functor. -/
lemma EquivalentFunctors.whiskerLeft_comp {W : SSet.{u}} {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) (T : W ⊗ Y ⟶ Z) :
    EquivalentFunctors (W ◁ f ≫ T) (W ◁ g ≫ T) := by
  rw [← equivalentFunctors_curry_iff, curry_natural_left, curry_natural_left]
  exact h.comp_right _

/-- Equivalent functors may be substituted in the first variable of a functor. -/
lemma EquivalentFunctors.whiskerRight_comp {W : SSet.{u}} {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) (T : Y ⊗ W ⟶ Z) :
    EquivalentFunctors (f ▷ W ≫ T) (g ▷ W ≫ T) := by
  have key (f : X ⟶ Y) : f ▷ W ≫ T = (β_ X W).hom ≫ W ◁ f ≫ (β_ W Y).hom ≫ T := by simp
  rw [key, key]
  exact (h.whiskerLeft_comp _).comp_left _

variable [Quasicategory Y] [Quasicategory Z]

/-- Functors to a full subcategory are equivalent if they are equivalent as functors to the
ambient quasicategory. -/
lemma EquivalentFunctors.of_comp_ι {P : Z _⦋0⦌ → Prop}
    {f g : X ⟶ (Z.fullEnhancedSubcategory P : SSet)}
    (h : EquivalentFunctors (f ≫ (Z.fullEnhancedSubcategory P).ι)
      (g ≫ (Z.fullEnhancedSubcategory P).ι)) : EquivalentFunctors f g := by
  let F := mapHomotopyCategory ((ihom X).map (Z.fullEnhancedSubcategory P).ι)
  have key (φ : X ⟶ (Z.fullEnhancedSubcategory P : SSet)) :
      ((ihom X).map (Z.fullEnhancedSubcategory P).ι).app _ ((ihomObj₀Equiv _ _).symm φ) =
        (ihomObj₀Equiv _ _).symm (φ ≫ (Z.fullEnhancedSubcategory P).ι) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
  exact ⟨F.preimageIso (eqToIso (congrArg mk (key f)) ≪≫ h.some ≪≫
    eqToIso (congrArg mk (key g).symm))⟩

/-- The predicate of lying in the essential image of a functor. -/
private def EssImage (k : Y ⟶ Z) (z : Z _⦋0⦌) : Prop := ∃ y, Nonempty (mk (k.app _ y) ≅ mk z)

/-- A fully faithful functor is an equivalence onto a full subcategory. -/
private lemma exists_isCategoricalEquivalence {k : Y ⟶ Z}
    (hk : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y k)) :
    ∃ l : Y ⟶ (Z.fullEnhancedSubcategory (EssImage k) : SSet),
      l ≫ (Z.fullEnhancedSubcategory (EssImage k)).ι = k ∧
      QCat.IsCategoricalEquivalence (X := ⟨Y, inferInstance⟩)
        (Y := ⟨(Z.fullEnhancedSubcategory (EssImage k) : SSet), inferInstance⟩)
        (ObjectProperty.homMk l) := by
  have h : Subcomplex.range k ≤ Z.fullEnhancedSubcategory (EssImage k) :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦ ⟨y, ⟨Iso.refl _⟩⟩
  have hl := Subcomplex.lift_ι k h
  have hlk (x y : Y _⦋0⦌) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (Subcomplex.lift k h)) := by
    have := hk x y
    rw [← hl, rightMappingSpace.map_comp] at this
    exact .of_postcomp _ (rightMappingSpace.map _ _ (Z.fullEnhancedSubcategory (EssImage k)).ι)
  refine ⟨_, hl, (QCat.isCategoricalEquivalence_iff _).2
    ⟨hlk, fun z ↦ ?_⟩⟩
  obtain ⟨y, ⟨e⟩⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 z.property
  refine ⟨y, nonempty_iso_mk_iff.1 ⟨(mapHomotopyCategory
    (Z.fullEnhancedSubcategory (EssImage k)).ι).preimageIso ?_⟩⟩
  exact eqToIso (congrArg mk congr($(hl).app _ y)) ≪≫ e

/-- Functors are equivalent if their composites with a fully faithful functor are. -/
theorem EquivalentFunctors.of_comp_fullyFaithful {f g : X ⟶ Y} {k : Y ⟶ Z}
    (hk : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y k))
    (h : EquivalentFunctors (f ≫ k) (g ≫ k)) : EquivalentFunctors f g := by
  obtain ⟨l, hl, hl'⟩ := exists_isCategoricalEquivalence hk
  refine .of_comp_right hl' (.of_comp_ι ?_)
  rwa [Category.assoc, Category.assoc, hl]

/-- **Lifting along a fully faithful functor.** A functor to `Z` whose values are equivalent to
values of a fully faithful functor `k : Y ⟶ Z` is equivalent to a composite with `k`. -/
theorem exists_equivalentFunctors_comp {k : Y ⟶ Z}
    (hk : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y k)) (c : X ⟶ Z)
    (hc : ∀ x, ∃ y, Nonempty (mk (k.app _ y) ≅ mk (c.app _ x))) :
    ∃ G : X ⟶ Y, EquivalentFunctors (G ≫ k) c := by
  obtain ⟨l, hl, hl'⟩ := exists_isCategoricalEquivalence hk
  have h : Subcomplex.range c ≤ Z.fullEnhancedSubcategory (EssImage k) :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 hc
  obtain ⟨r, -, hr⟩ := hl'.exists_equivalentFunctors
  refine ⟨Subcomplex.lift c h ≫ r, ?_⟩
  have := (hr.comp_left (Subcomplex.lift c h)).comp_right
    (Z.fullEnhancedSubcategory (EssImage k)).ι
  rw [Category.comp_id, Subcomplex.lift_ι] at this
  refine .trans (.of_eq ?_) this
  exact ((congrArg ((Subcomplex.lift c h ≫ r) ≫ ·) hl).symm.trans
    (Category.assoc (Subcomplex.lift c h) r _)).trans
      ((congrArg (Subcomplex.lift c h ≫ ·) (Category.assoc r l _).symm).trans
        (Category.assoc _ _ _).symm)

end SSet

end
