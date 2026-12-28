/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.VerticalEdges
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanCovariantLift
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramReflection
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckDescent
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness

/-!
# Covariant descent of correspondences

Every diagram of correspondences with invertible left legs comes from
a diagram of admissible arrows, up to a natural equivalence. Moreover
the original maps to the underlying quasicategory are determined up
to equivalence by their covariant images.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

lemma isAdmissible_project_iff (p : X ⟶ C) :
    IsAdmissible E (twistedArrowProjection.app X ≫ p) ↔
      Subcomplex.range p ≤ wideSubcategory C E := by
  constructor
  · intro h
    rw [range_le_wideSubcategory_iff]
    intro w
    have hw : yonedaEquiv (right ≫ spanAnima.run w ≫ twistedArrowProjection.app X ≫ p) ∈ E :=
      (h ⦋1⦌ w).mem (𝟙 _) 1 le_rfl
    have hr : right ≫ lower.{u} ⦋1⦌ = 𝟙 _ :=
      NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ lower_right)
    rwa [← Category.assoc (spanAnima.run w), spanAnima.run_projection,
      ← Category.assoc right, ← Category.assoc right, hr, Category.id_comp,
      yonedaEquiv_comp, Equiv.apply_symm_apply] at hw
  · intro h
    have h' := isAdmissible_toTwistedArrow (Subcomplex.lift p h ≫ covariant E)
    rwa [toTwistedArrow_comp_covariant, Subcomplex.lift_ι] at h'

theorem exists_iso_covariant_of_fstLeg (hE : IsGeometricSetup C E) (p : X ⟶ corr C E)
    (hp : ∀ w : X _⦋1⦌, (Edge.mk' (fstLeg (p.app _ w))).IsEquivalence) :
    ∃ v : X ⟶ (wideSubcategory C E : SSet), Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (v ≫ covariant E)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p)) := by
  obtain ⟨u, e, he⟩ :=
    (isLocalization_twistedArrowProjection X).exists_factorization_up_to_equivalence
      (toTwistedArrow p) (inverts_iff.mp (inverts_verticalEdges_of_fstLeg p hp))
  have hu := (isAdmissible_project_iff u).mp
    (IsAdmissible.of_isEquivalence hE he (isAdmissible_toTwistedArrow p))
  refine ⟨Subcomplex.lift u hu, nonempty_iso_of_toTwistedArrow hE ?_⟩
  rw [toTwistedArrow_comp_covariant, Subcomplex.lift_ι]
  exact HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨e, he⟩

theorem nonempty_iso_covariant_iff (hE : IsGeometricSetup C E)
    (p q : X ⟶ (wideSubcategory C E : SSet)) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (p ≫ covariant E)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (q ≫ covariant E))) ↔
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (p ≫ (wideSubcategory C E).ι)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (q ≫ (wideSubcategory C E).ι))) := by
  rw [← nonempty_iso_toTwistedArrow_iff hE, toTwistedArrow_comp_covariant,
    toTwistedArrow_comp_covariant, (isLocalization_twistedArrowProjection X).nonempty_iso_comp_iff]
  rfl

end SSet.corr
