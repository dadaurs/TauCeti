/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantDescent
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramEquivalence

/-!
# Correspondences for the minimal geometric setup

For a quasicategory with only the equivalences marked, the contravariant functor
from its opposite to its correspondences is a categorical equivalence. The
inverse descends the universal interval diagram along the upper projection.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- Descent of a family of correspondences with invertible horizontal arrows. -/
theorem exists_iso_contravariant_of_inverts (hE : IsGeometricSetup C E) (p : X ⟶ corr C E)
    (hp : Inverts (horizontalEdges X) (toTwistedArrow p)) :
    ∃ v : X ⟶ C.op, Nonempty
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (v ≫ contravariant hE)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p)) := by
  obtain ⟨v, h⟩ := exists_contravariant_of_inverts hE p hp
  exact ⟨v, nonempty_iso_of_toTwistedArrow hE h⟩

/-- Correspondences whose right legs are equivalences recover the opposite. -/
theorem isCategoricalEquivalence_contravariant (C : SSet.{u}) [Quasicategory C] :
    QCat.IsCategoricalEquivalence
      (X := ⟨C.op, inferInstance⟩)
      (Y := ⟨corr C (C.core.obj (op ⦋1⦌)), quasicategory isGeometricSetup_core⟩)
      (ObjectProperty.homMk (contravariant isGeometricSetup_core)) := by
  have hE := isGeometricSetup_core (C := C)
  have := quasicategory hE
  let p := 𝟙 (corr C (C.core.obj (op ⦋1⦌)))
  obtain ⟨v, h⟩ := exists_contravariant_of_inverts hE p
    ((isAdmissible_core_iff _).mp (isAdmissible_toTwistedArrow p))
  obtain ⟨α, hα⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp
    (nonempty_iso_comp_contravariant_id hE v h)
  obtain ⟨β, hβ⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp
    (nonempty_iso_of_toTwistedArrow hE h)
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp
    (ObjectProperty.homMk v) (α := α) hα (β := β) hβ

end SSet.corr
