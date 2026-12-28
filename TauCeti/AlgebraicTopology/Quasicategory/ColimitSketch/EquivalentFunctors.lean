/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearOver

/-!
# Equivalent functors

We record the calculus of functors of quasicategories up to natural equivalence.

## Main definitions

* `SSet.EquivalentFunctors f g`: there is a natural equivalence from `f` to `g`.

## Main results

* `SSet.QCat.IsCategoricalEquivalence.exists_equivalentFunctors`: a categorical equivalence has an
  inverse up to natural equivalence.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

/-- Two functors are equivalent if there is a natural equivalence between them. -/
@[expose]
def EquivalentFunctors {X Y : SSet.{u}} (f g : X ⟶ Y) : Prop :=
  Nonempty (mk ((ihomObj₀Equiv _ _).symm f) ≅ mk ((ihomObj₀Equiv _ _).symm g))

namespace EquivalentFunctors

variable {X Y Z : SSet.{u}} {f g h : X ⟶ Y}

lemma refl (f : X ⟶ Y) : EquivalentFunctors f f := ⟨Iso.refl _⟩

lemma of_eq (h : f = g) : EquivalentFunctors f g := h ▸ refl f

lemma symm (h : EquivalentFunctors f g) : EquivalentFunctors g f := h.map .symm

lemma trans (h₁ : EquivalentFunctors f g) (h₂ : EquivalentFunctors g h) :
    EquivalentFunctors f h := ⟨h₁.some ≪≫ h₂.some⟩

/-- Equivalent functors have equivalent values. -/
lemma nonempty_iso_app (h : EquivalentFunctors f g) (x : X _⦋0⦌) :
    Nonempty (mk (f.app _ x) ≅ mk (g.app _ x)) := by
  obtain ⟨e⟩ := h
  have h' (φ : X ⟶ Y) : (evalAt x Y).app (op ⦋0⦌) ((ihomObj₀Equiv _ _).symm φ) = φ.app _ x :=
    evalAt_app_ihomObj₀Equiv_symm x φ
  exact ⟨(eqToIso (congrArg mk (h' f))).symm ≪≫ (mapHomotopyCategory (evalAt x Y)).mapIso e ≪≫
    eqToIso (congrArg mk (h' g))⟩

lemma comp_right (h : EquivalentFunctors f g) (k : Y ⟶ Z) :
    EquivalentFunctors (f ≫ k) (g ≫ k) := nonempty_iso_mk_comp h k

lemma comp_left (h : EquivalentFunctors f g) (k : Z ⟶ X) :
    EquivalentFunctors (k ≫ f) (k ≫ g) := nonempty_iso_mk_precomp k h

lemma iff_exists_edge [Quasicategory Y] : EquivalentFunctors f g ↔
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g), e.IsEquivalence :=
  nonempty_iso_mk_iff

lemma piObjLift {J : Type} {B : J → SSet.{u}} [∀ j, Quasicategory (B j)] {f g : ∀ j, X ⟶ B j}
    (h : ∀ j, EquivalentFunctors (f j) (g j)) :
    EquivalentFunctors (piObj.lift f) (piObj.lift g) := nonempty_iso_mk_piObjLift h

lemma isContinuous_iff {ι : Type w'} {K : ι → SSet.{u}} {X : ColimitSketch K} [Quasicategory Y]
    {f g : X.carrier ⟶ Y} (h : EquivalentFunctors f g) : X.IsContinuous f ↔ X.IsContinuous g := by
  obtain ⟨e, he⟩ := iff_exists_edge.1 h
  exact ColimitSketch.isContinuous_iff_of_isEquivalence he

lemma preservesColimitsOfShapes_iff {ι : Type w'} (K : ι → SSet.{u}) [Quasicategory Y]
    (h : EquivalentFunctors f g) :
    PreservesColimitsOfShapes K f ↔ PreservesColimitsOfShapes K g :=
  h.isContinuous_iff (X := .ofSSet K X)

end EquivalentFunctors

/-- A categorical equivalence has an inverse up to natural equivalence. -/
lemma QCat.IsCategoricalEquivalence.exists_equivalentFunctors {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) : ∃ g : Y.obj ⟶ X.obj,
      EquivalentFunctors (f.hom ≫ g) (𝟙 _) ∧ EquivalentFunctors (g ≫ f.hom) (𝟙 _) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  exact ⟨e.inv.hom,
    (EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_iso e.unit)).symm,
    EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_iso e.counit)⟩

/-- Equivalence of functors can be checked after composition with a categorical equivalence. -/
lemma EquivalentFunctors.of_comp_right {X Y Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z]
    {f g : X ⟶ Y} {k : Y ⟶ Z}
    (hk : QCat.IsCategoricalEquivalence (X := ⟨Y, inferInstance⟩) (Y := ⟨Z, inferInstance⟩)
      (ObjectProperty.homMk k)) (h : EquivalentFunctors (f ≫ k) (g ≫ k)) :
    EquivalentFunctors f g := by
  obtain ⟨l, hl, -⟩ := hk.exists_equivalentFunctors
  have hl (f : X ⟶ Y) : EquivalentFunctors f ((f ≫ k) ≫ l) :=
    .trans (.of_eq (Category.comp_id f).symm) (hl.symm.comp_left f)
  exact (hl f).trans ((h.comp_right l).trans (hl g).symm)

/-- A functor preserves colimits if its composite with a categorical equivalence does. -/
lemma PreservesColimitsOfShapes.of_comp_right {ι : Type w'} {K : ι → SSet.{u}} {X : SSet.{u}}
    {Y Z : QCat.{u}} {f : X ⟶ Y.obj} {k : Y ⟶ Z} (hk : QCat.IsCategoricalEquivalence k)
    (h : PreservesColimitsOfShapes K (f ≫ k.hom)) : PreservesColimitsOfShapes K f := by
  obtain ⟨e, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 hk
  have he : QCat.IsCategoricalEquivalence e.inv :=
    (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have h₁ : EquivalentFunctors f ((f ≫ e.hom.hom) ≫ e.inv.hom) :=
    .trans (.of_eq (Category.comp_id f).symm)
      ((EquivalentFunctors.iff_exists_edge.2 (QCat.exists_isEquivalence_of_iso e.unit)).comp_left f)
  exact (h₁.preservesColimitsOfShapes_iff K).2 (h.comp (he.preservesColimitsOfShapes K))

end SSet

end
