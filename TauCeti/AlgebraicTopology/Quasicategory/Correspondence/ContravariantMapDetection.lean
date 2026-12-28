/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapTwist

/-!
# Detecting equivalences on twisted families

Whenever maps to Y correspond naturally to maps from right twisted
arrows into a Kan complex Z, this correspondence preserves and detects
weak homotopy equivalences. In particular, one can test maps to a
correspondence mapping space directly on the parameterized spans.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.corr

variable {Y Z K : SSet.{u}} [KanComplex Z]
  (e : ∀ X : SSet.{u}, (X ⟶ Y) ≃ (twistedArrow.obj X ⟶ Z))
  (he : ∀ {X X' : SSet.{u}} (g : X' ⟶ X) (f : X ⟶ Y),
    e X' (g ≫ f) = twistedArrow.map g ≫ e X f)

include he in
/-- The evaluation on the universal family is a weak equivalence. -/
lemma isWeakHomotopyEquivalence_evaluation :
    IsWeakHomotopyEquivalence (e Y (𝟙 Y)) := by
  let p := (e Z).symm (twistedArrowProjection.app Z)
  have hp : IsWeakHomotopyEquivalence p :=
    ordinalSubdivision.isWeakHomotopyEquivalence_comparison firstHalf
      twistedArrow_stdSimplex_isWeaklyContractible e (fun g f ↦ he g f)
  have := (twistedArrow_weakEquivalence_iff p).2 hp
  have h : IsWeakHomotopyEquivalence (twistedArrow.map p ≫ e Y (𝟙 Y)) := by
    rw [← he, Category.comp_id, show e Z p = _ from (e Z).apply_symm_apply _]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_precomp (twistedArrow.map p) _

include he in
/-- A map to the representing object is a weak equivalence if and only if
its twisted family is a weak equivalence. -/
theorem isWeakHomotopyEquivalence_iff_of_twisted_family (g : K ⟶ Y) :
    IsWeakHomotopyEquivalence g ↔ IsWeakHomotopyEquivalence (e K g) := by
  have hu := isWeakHomotopyEquivalence_evaluation e he
  have hg := he g (𝟙 Y)
  rw [Category.comp_id] at hg
  rw [← twistedArrow_weakEquivalence_iff, hg]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦
    IsWeakHomotopyEquivalence.of_postcomp (twistedArrow.map g) (e Y (𝟙 Y))⟩

namespace spanAnima

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C]

/-- Test a map to the two-sided mapping space by its associated span family. -/
theorem isWeakHomotopyEquivalence_iff_homEquiv
    (hE : IsGeometricSetup C E) (x y : (corr C E) _⦋0⦌)
    (g : K ⟶ (corr C E).mappingSpace x y) :
    IsWeakHomotopyEquivalence g ↔ IsWeakHomotopyEquivalence (homEquiv x y hE K g) :=
  isWeakHomotopyEquivalence_iff_of_twisted_family (homEquiv x y hE)
    (fun i f ↦ homEquiv_naturality hE x y i f) g

end spanAnima

end SSet.corr
