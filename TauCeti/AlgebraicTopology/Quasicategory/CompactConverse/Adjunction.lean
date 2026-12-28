/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.ColimitDetection
public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.UniversalArrow
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram

/-!
# The compactness criterion for right adjoints

For a left adjoint defined on a κ-accessible quasicategory, preserving
κ-compact objects is equivalent to the right adjoint preserving κ-filtered
colimits. In the reverse direction of the mapping-space argument it suffices
to have universal arrows with compact targets at the generators. The cardinal
of generation can even differ from the cardinal of the colimits being tested.

## References

* J. Lurie, Higher Topos Theory, Proposition 5.5.7.2.
-/

public section

open CategoryTheory SSet Simplicial

universe w v u

namespace SSet

variable {C D : SSet.{u}} [Quasicategory C] {S : Set (C _⦋0⦌)} {κ : Cardinal.{w}}

/-- Suppose `S` generates and its vertices are μ-compact. If each vertex
of `S` admits a universal arrow to `G` with μ-compact target, then `G`
preserves μ-filtered colimits. -/
theorem GeneratesUnderCardinalFilteredColimits.preservesCardinalFilteredColimits_of_comma
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (G : D ⟶ C) (μ : Cardinal.{v})
    [HasCardinalFilteredColimits C μ] (hc : ∀ x ∈ S, IsCardinalCompact x μ)
    (h : ∀ x ∈ S, ∃ z : (comma G x) _⦋0⦌, (comma G x).IsInitialVertex z ∧
      IsCardinalCompact ((comma.π G x).app _ z) μ) :
    PreservesCardinalFilteredColimits G μ where
  isColimit_map K _ _ p q hq c ha := by
    obtain ⟨d, hd⟩ := HasCardinalFilteredColimits.exists_isColimit μ q
    apply hS.isColimit_of_comma_map hd
    · intro x hx
      have := hc x hx
      exact IsCardinalCompact.isWeakHomotopyEquivalence_map μ hd
    · intro x hx
      obtain ⟨z, hz, _⟩ := h x hx
      exact (hz.isWeakHomotopyEquivalence_comma_map_iff_map hq c).1
        (IsCardinalCompact.isWeakHomotopyEquivalence_map μ ha)

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {κ : Cardinal.{w}} {S : Set (C.obj _⦋0⦌)}

include adj

/-- To test a right adjoint on μ-filtered colimits it suffices to check
that a generating family of μ-compact objects has μ-compact images. -/
theorem rightAdjoint_preservesCardinalFilteredColimits_of_generators
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (μ : Cardinal.{v})
    [SSet.HasCardinalFilteredColimits C.obj μ] (hc : ∀ x ∈ S, IsCardinalCompact x μ)
    (hF : ∀ x ∈ S, IsCardinalCompact (F.hom.app _ x) μ) :
    SSet.PreservesCardinalFilteredColimits G.hom μ := by
  refine hS.preservesCardinalFilteredColimits_of_comma G.hom μ hc fun x hx ↦ ?_
  obtain ⟨z, hz, he⟩ := adj.exists_isInitialVertex_comma x
  exact ⟨z, hz, he.symm ▸ hF x hx⟩

/-- The compactness criterion on a specified generating family. -/
theorem rightAdjoint_preservesCardinalFilteredColimits_iff_of_generators
    (hS : GeneratesUnderCardinalFilteredColimits S κ) (μ : Cardinal.{v})
    [SSet.HasCardinalFilteredColimits C.obj μ] [SSet.HasCardinalFilteredColimits D.obj μ]
    (hc : ∀ x ∈ S, IsCardinalCompact x μ) :
    SSet.PreservesCardinalFilteredColimits G.hom μ ↔
      ∀ x ∈ S, IsCardinalCompact (F.hom.app _ x) μ := by
  refine ⟨fun _ x hx ↦ ?_, adj.rightAdjoint_preservesCardinalFilteredColimits_of_generators
    hS μ hc⟩
  have := hc x hx
  exact adj.isCardinalCompact_obj x μ

/-- **The compactness criterion for right adjoints** at a fixed accessibility
cardinal. The codomain of the left adjoint need only admit the relevant
colimits. -/
theorem rightAdjoint_preservesCardinalFilteredColimits_iff (κ : Cardinal.{w})
    [SSet.IsCardinalAccessible C.obj κ] [SSet.HasCardinalFilteredColimits D.obj κ] :
    SSet.PreservesCardinalFilteredColimits G.hom κ ↔ QCat.PreservesCompactObjects F κ := by
  rw [QCat.preservesCompactObjects_iff]
  refine ⟨fun _ x _ ↦ adj.isCardinalCompact_obj x κ, fun hF ↦ ?_⟩
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  obtain ⟨S, _, hc, hS⟩ := SSet.IsCardinalAccessible.exists_generators (C := C.obj) (κ := κ)
  exact adj.rightAdjoint_preservesCardinalFilteredColimits_of_generators hS κ hc
    fun x hx ↦ hF x (hc x hx)

end CategoryTheory.Bicategory.Adjunction
