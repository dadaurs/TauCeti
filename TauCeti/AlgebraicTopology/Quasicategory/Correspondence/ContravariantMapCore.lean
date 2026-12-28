/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramTransport

/-!
# Equivalences in the correspondence quasicategory

A correspondence is invertible precisely when both of its legs are
invertible. More generally a diagram in the correspondence category
lands in the core exactly when its twisted-arrow diagram does. The
key observation is that the universal interval diagram restricted
to the core has a subdivided Kan complex as domain.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  (hE : IsGeometricSetup C E)

omit [Quasicategory C] in
private lemma legs_of_range (s : (corr C E) _⦋1⦌) (hs : Subcomplex.range s.val ≤ C.core) :
    (Edge.mk' (fstLeg s)).IsEquivalence ∧ (Edge.mk' (sndLeg s)).IsEquivalence := by
  constructor
  · exact (range_le_core_iff_isEquivalence_yonedaEquiv (left ≫ s.val)).mp
      ((Subfunctor.range_comp_le _ _).trans hs)
  · exact (range_le_core_iff_isEquivalence_yonedaEquiv (right ≫ s.val)).mp
      ((Subfunctor.range_comp_le _ _).trans hs)

include hE

/-- The twisted-arrow presentation preserves and detects diagrams of equivalences. -/
theorem range_le_core_iff_toTwistedArrow (p : X ⟶ corr C E) :
    Subcomplex.range p ≤ (corr C E).core ↔ Subcomplex.range (toTwistedArrow p) ≤ C.core := by
  have := quasicategory hE
  constructor
  · intro h
    let q := Subcomplex.lift p h
    have e : q ≫ (corr C E).core.ι = p := rfl
    rw [← e, toTwistedArrow_precomp]
    exact (Subfunctor.range_comp_le _ _).trans
      (ordinalSubdivision.range_le_core double (toTwistedArrow (corr C E).core.ι))
  · intro h
    rw [range_le_core_iff]
    intro x
    refine (legs_of_range (p.app _ x) ?_).elim (isEquivalence_of_legs hE _)
    rw [← diagram_toTwistedArrow, diagram]
    exact (Subfunctor.range_comp_le _ _).trans ((Subfunctor.range_comp_le _ _).trans h)

/-- A simplex lies in the core exactly when its whole interval diagram
lies in the core of the ambient quasicategory. -/
theorem mem_core_iff_range {n : SimplexCategoryᵒᵖ} (s : (corr C E).obj n) :
    s ∈ (corr C E).core.obj n ↔ Subcomplex.range s.val ≤ C.core := by
  constructor
  · intro hs
    let p := (corr C E).core.ι
    let t : ((corr C E).core : SSet).obj n := ⟨s, hs⟩
    have h := (range_le_core_iff_toTwistedArrow hE p).mp (Subfunctor.range_ι _).le
    change Subcomplex.range (p.app _ t).val ≤ C.core
    rw [← diagram_toTwistedArrow, diagram]
    exact (Subfunctor.range_comp_le _ _).trans ((Subfunctor.range_comp_le _ _).trans h)
  · intro hs
    rw [SSet.mem_core_iff]
    intro a
    exact (legs_of_range ((corr C E).map a.op s)
      ((Subfunctor.range_comp_le (shape.map a) s.val).trans hs)).elim (isEquivalence_of_legs hE _)

/-- An edge of the correspondence quasicategory is invertible exactly
when both legs of its span are invertible. -/
theorem isEquivalence_iff_legs (s : (corr C E) _⦋1⦌) :
    (Edge.mk' s).IsEquivalence ↔ (Edge.mk' (fstLeg s)).IsEquivalence ∧
      (Edge.mk' (sndLeg s)).IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun ⟨hl, hr⟩ ↦ isEquivalence_of_legs hE s hl hr⟩
  have hs := (mem_core_iff_range hE s).mp ((Edge.edge_mem_core_iff _).mpr h)
  exact legs_of_range s hs

end SSet.corr
