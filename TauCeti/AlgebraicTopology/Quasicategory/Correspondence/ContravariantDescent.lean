/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedLocalization
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapOpposite
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness

/-!
# Descent to the opposite along the upper interval projection

For any geometric setup, a functor to correspondences comes from the opposite
up to equivalence on twisted diagrams precisely when it inverts horizontal
edges. In that case the functor to the opposite is determined up to equivalence.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalClosed Opposite

namespace SSet.corr

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

lemma toTwistedArrow_comp_contravariant (hE : IsGeometricSetup C E) (v : X ⟶ C.op) :
    toTwistedArrow (v ≫ contravariant hE) =
      upperProjection X ≫ (opEquivalence.toAdjunction.homEquiv X C).symm v := by
  rw [toTwistedArrow_precomp, toTwistedArrow_contravariant, upperProjection_comp]

theorem exists_contravariant_of_inverts (hE : IsGeometricSetup C E) (p : X ⟶ corr C E)
    (hp : Inverts (horizontalEdges X) (toTwistedArrow p)) :
    ∃ v : X ⟶ C.op, Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm
        (toTwistedArrow (v ≫ contravariant hE))) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow p))) := by
  obtain ⟨u, e, he⟩ := (isLocalization_upperProjection X).exists_factorization_up_to_equivalence
    (toTwistedArrow p) fun w hw ↦ (Edge.isEquivalence_mk'_edge_iff _).mp (hp w hw)
  refine ⟨(opEquivalence.toAdjunction.homEquiv X C) u, ?_⟩
  erw [toTwistedArrow_comp_contravariant, Equiv.symm_apply_apply]
  exact HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨e, he⟩

theorem nonempty_iso_of_contravariant (hE : IsGeometricSetup C E) {p q : X ⟶ C.op}
    (h : Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow (p ≫ contravariant hE))) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow (q ≫ contravariant hE))))) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm q)) := by
  rw [toTwistedArrow_comp_contravariant, toTwistedArrow_comp_contravariant] at h
  have h' := nonempty_iso_opHomEquiv ((isLocalization_upperProjection X).nonempty_iso_comp_iff
    _ _ |>.mp h)
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact h'

theorem nonempty_iso_comp_contravariant_id (hE : IsGeometricSetup C E)
    (v : corr C E ⟶ C.op)
    (h : Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow (v ≫ contravariant hE))) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow (𝟙 (corr C E)))))) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (contravariant hE ≫ v)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (𝟙 C.op))) := by
  obtain ⟨i⟩ := h
  apply nonempty_iso_of_contravariant hE
  have j := (mapHomotopyCategory ((pre (twistedArrow.map (contravariant hE))).app C)).mapIso i
  rw [Category.assoc, Category.id_comp, toTwistedArrow_precomp]
  simpa only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
    ← toTwistedArrow_precomp, Category.comp_id] using Nonempty.intro j

end SSet.corr
