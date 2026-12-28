/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckCore
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckEmpty
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.RelativeComparison

/-!
# The comparison for marked diagrams on maximal subgroupoids

Apply the relative universal property with empty boundary. This produces
a weak homotopy equivalence from the core of admissible marked diagrams
on twisted arrows to the core of marked diagrams in correspondences.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open Limits

namespace SSet.corr

variable {X C : SSet.{u}} {E : Set (C _⦋1⦌)}
  (W : Set ((twistedArrow.obj X) _⦋1⦌))

/-- The forgetful map to the whole category of diagrams on twisted arrows. -/
noncomputable abbrev admissibleDiagramsι (C : SSet.{u}) (E : Set (C _⦋1⦌)) :
    admissibleDiagrams X C E W ⟶ (ihom (twistedArrow.obj X)).obj C :=
  ((functorsInverting W C : SSet).fullEnhancedSubcategory
    (fun b ↦ IsAdmissible E (ihomObj₀Equiv _ _ b.val))).ι ≫ (functorsInverting W C).ι

lemma admissibleDiagrams_iff {K : SSet.{u}} (v : K ⟶ (ihom (twistedArrow.obj X)).obj C) :
    (∃ u : K ⟶ admissibleDiagrams X C E W, u ≫ admissibleDiagramsι W C E = v) ↔
      ∀ k, IsAdmissible E (ihomObj₀Equiv _ _ (v.app _ k)) ∧
        Inverts W (ihomObj₀Equiv _ _ (v.app _ k)) := by
  let P := fun b : (functorsInverting W C : SSet) _⦋0⦌ ↦
    IsAdmissible E (ihomObj₀Equiv _ _ b.val)
  constructor
  · rintro ⟨u, rfl⟩ k
    exact ⟨(mem_fullEnhancedSubcategory_obj_zero_iff P _).mp (u.app _ k).property,
      inverts_iff.mpr ((mem_functorsInverting_obj_zero_iff W _).mp (u.app _ k).val.property)⟩
  · intro h
    let f := Subcomplex.lift v ((range_le_functorsInverting_iff W v).mpr
      fun k ↦ inverts_iff.mp (h k).2)
    exact ⟨Subcomplex.lift f ((range_le_fullEnhancedSubcategory_iff P f).mpr
      fun k ↦ (h k).1), rfl⟩

/-- Diagrams with values in correspondences satisfying the marking tests. -/
noncomputable abbrev markedDiagrams (X C : SSet.{u}) (E : Set (C _⦋1⦌))
    (W : Set ((twistedArrow.obj X) _⦋1⦌)) : SSet.{u} :=
  diagramAnima.fullDiagrams (fun f : X ⟶ corr C E ↦ Inverts W (toTwistedArrow f))

namespace relative

variable [Quasicategory C]

/-- Identify the core of marked admissible diagrams with the relative
target over the empty simplicial set. -/
noncomputable def targetIso (C : SSet.{u}) [Quasicategory C] (E : Set (C _⦋1⦌)) :
    ((admissibleDiagrams X C E W).core : SSet) ≅
      target (initial.to X) (initial.to (corr C E)) W :=
  (diagramAnima.exists_coreIso (twistedArrow.map (initial.to X))
    (toTwistedArrow (initial.to (corr C E))) (fun f ↦ IsAdmissible E f ∧ Inverts W f)
    (initialIsInitial.ofStrict (twistedArrowProjection.app _))
    (admissibleDiagramsι W C E) (admissibleDiagrams_iff W)).choose

@[reassoc]
lemma targetIso_hom_ι (E : Set (C _⦋1⦌)) :
    (targetIso W C E).hom ≫ diagramAnima.ι _ _ _ =
      (admissibleDiagrams X C E W).core.ι ≫ admissibleDiagramsι W C E :=
  (diagramAnima.exists_coreIso (twistedArrow.map (initial.to X))
    (toTwistedArrow (initial.to (corr C E))) (fun f ↦ IsAdmissible E f ∧ Inverts W f)
    (initialIsInitial.ofStrict (twistedArrowProjection.app _))
    (admissibleDiagramsι W C E) (admissibleDiagrams_iff W)).choose_spec

/-- Assemble a marked diagram into a diagram of correspondences. -/
noncomputable def comparisonCore (hE : IsGeometricSetup C E) :
    ((admissibleDiagrams X C E W).core : SSet) ⟶ (markedDiagrams X C E W).core := by
  have := quasicategory hE
  exact (targetIso W C E).hom ≫ comparison (initial.to X) (initial.to (corr C E)) W hE ≫
    (diagramAnima.coreIsoOfIsInitial (initial.to X) (initial.to (corr C E))
      (fun f ↦ Inverts W (toTwistedArrow f)) initialIsInitial).inv

theorem isWeakHomotopyEquivalence_comparisonCore (hE : IsGeometricSetup C E) :
    IsWeakHomotopyEquivalence (comparisonCore W hE) := by
  have := quasicategory hE
  have := isWeakHomotopyEquivalence_comparison hE (initial.to X)
    (initial.to (corr C E)) W
  unfold comparisonCore
  infer_instance

end relative

end SSet.corr
