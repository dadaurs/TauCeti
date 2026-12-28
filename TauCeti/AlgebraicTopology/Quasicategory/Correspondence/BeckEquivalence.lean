/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckDescent

/-!
# The categorical universal property of grid transfer on twisted arrows

Precomposition with the endpoint projection is an equivalence of
quasicategories from Cartesian grids to admissible diagrams inverting
the endpoint tests. Morphisms here are all natural transformations.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The admissible diagrams among those functors inverting a prescribed
class of edges of the twisted arrow object. -/
noncomputable abbrev admissibleDiagrams (X C : SSet.{u}) (E : Set (C _⦋1⦌))
    (W : Set ((twistedArrow.obj X) _⦋1⦌)) : SSet.{u} :=
  (functorsInverting W C : SSet).fullEnhancedSubcategory
    (fun b ↦ IsAdmissible E (ihomObj₀Equiv _ _ b.val))

namespace IsGrid

/-- Cartesian grids and their natural transformations. -/
noncomputable abbrev diagrams (X Y C : SSet.{u}) (E : Set (C _⦋1⦌)) : SSet.{u} :=
  ((ihom (X ⊗ Y)).obj C).fullEnhancedSubcategory
    (fun a ↦ IsGrid E (ihomObj₀Equiv _ _ a))

variable [Quasicategory C]

/-- Pull Cartesian grids back to the twisted arrow object. -/
noncomputable def pullback (X Y C : SSet.{u}) [Quasicategory C] (E : Set (C _⦋1⦌)) :
    diagrams X Y C E ⟶ admissibleDiagrams (X ⊗ Y.op) C E (marked X Y) :=
  fullEnhancedSubcategory.map (functorsInverting.precomp (projection X Y)
    (isLocalization_projection X Y).isIso_homotopyCategoryHomMk_map C) fun a ha ↦ by
      rw [functorsInverting.ihomObj₀Equiv_precomp_app]
      exact (isAdmissible_projection_iff _).2 ha

private lemma restrict {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {f : A ⟶ B}
    (hf : QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk f))
    {P : A _⦋0⦌ → Prop} {Q : B _⦋0⦌ → Prop}
    (h : ∀ a, P a ↔ Q (f.app _ a))
    (hQ : ∀ ⦃b b' : B _⦋0⦌⦄ (e : Edge b b'), e.IsEquivalence → Q b → Q b') :
    QCat.IsCategoricalEquivalence
      (X := ⟨A.fullEnhancedSubcategory P, inferInstance⟩)
      (Y := ⟨B.fullEnhancedSubcategory Q, inferInstance⟩)
      (ObjectProperty.homMk (fullEnhancedSubcategory.map f fun a ↦ (h a).mp)) := by
  have hp : P = fun a ↦ Q (f.app _ a) := funext fun a ↦ propext (h a)
  subst P
  exact hf.fullEnhancedSubcategory_map Q hQ

theorem isCategoricalEquivalence_pullback (hE : IsGeometricSetup C E) (X Y : SSet.{u}) :
    QCat.IsCategoricalEquivalence
      (X := ⟨diagrams X Y C E, inferInstance⟩)
      (Y := ⟨admissibleDiagrams (X ⊗ Y.op) C E (marked X Y), inferInstance⟩)
      (ObjectProperty.homMk (pullback X Y C E)) := by
  refine restrict ((isLocalization_projection X Y).isCategoricalEquivalence C)
    (P := fun a ↦ IsGrid E (ihomObj₀Equiv _ _ a))
    (Q := fun b ↦ IsAdmissible E (ihomObj₀Equiv _ _ b.val)) ?_ ?_
  · intro a
    rw [functorsInverting.ihomObj₀Equiv_precomp_app]
    exact (isAdmissible_projection_iff _).symm
  · intro b b' e he hb
    have hα := (Edge.isEquivalence_ofEq_iff (e := e.map (Subcomplex.ι _))
      ((ihomObj₀Equiv _ C).symm_apply_apply b.val).symm
      ((ihomObj₀Equiv _ C).symm_apply_apply b'.val).symm).2 (he.map _)
    exact IsAdmissible.of_isEquivalence hE hα.invStruct.invStructInv.isEquivalence hb

end IsGrid

end SSet.corr
