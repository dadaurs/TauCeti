/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Conservative
public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Generators
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors

/-!
# Conservative restriction to generators

For a quasicategory generated under filtered colimits, restriction along any
functor with generating image reflects equivalences of transformations between
functors preserving those colimits. This applies to the full quasicategory of
colimit-preserving functors occurring in presentable categories. Neither full
faithfulness of the generating functor nor existence of colimits in the target
is required.
-/

public section

open CategoryTheory MonoidalClosed Simplicial

universe w u

namespace SSet

namespace GeneratesUnderCardinalFilteredColimits

variable {A C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {κ : Cardinal.{w}} (i : A ⟶ C)
    (hi : GeneratesUnderCardinalFilteredColimits (Set.range (i.app (.op ⦋0⦌))) κ)

include hi

/-- Restriction along a map with generating image detects equivalences
between functors preserving the filtered colimits of the presentation. -/
theorem isEquivalence_map_pre_iff {F G : ((ihom C).obj D) _⦋0⦌}
    [PreservesCardinalFilteredColimits (ihomObj₀Equiv C D F) κ]
    [PreservesCardinalFilteredColimits (ihomObj₀Equiv C D G) κ] (α : Edge F G) :
    (α.map ((pre i).app D)).IsEquivalence ↔ α.IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv C D).symm.surjective F
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv C D).symm.surjective G
  simp only [Equiv.apply_symm_apply] at *
  let H := ihomEdgeEquiv f g α
  suffices ((ihomEdgeEquiv f g).symm H).IsEquivalence by
    simpa only [H, Equiv.symm_apply_apply] using this
  rw [hi.isEquivalence_iff H]
  rintro _ ⟨a, rfl⟩
  rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h.map (evalAt a D))
  simp only [H, Equiv.symm_apply_apply, Edge.map_edge, ← NatTrans.comp_app_apply,
    pre_app_comp_evalAt]

/-- In any conservative family of such functors, restriction to the
generating diagram is conservative. In particular this applies to the
inclusion of a full functor subcategory. -/
theorem reflectsIsomorphisms_pre {W : SSet.{u}} [Quasicategory W]
    (P : W ⟶ (ihom C).obj D) [(mapHomotopyCategory P).ReflectsIsomorphisms]
    (hP : ∀ x : W _⦋0⦌, PreservesCardinalFilteredColimits
      (ihomObj₀Equiv C D (P.app _ x)) κ) :
    (mapHomotopyCategory (P ≫ (pre i).app D)).ReflectsIsomorphisms := by
  rw [reflectsIsomorphisms_mapHomotopyCategory_iff]
  intro x y e he
  have := hP x
  have := hP y
  apply (reflectsIsomorphisms_mapHomotopyCategory_iff P).1 inferInstance e
  apply (hi.isEquivalence_map_pre_iff i (e.map P)).1
  exact (Edge.isEquivalence_iff_of_edge_eq (e := e.map (P ≫ (pre i).app D)) rfl).1 he

end GeneratesUnderCardinalFilteredColimits

/-- Restricting small-colimit-preserving functors to a generating diagram
is conservative. The cardinal of generation and the small colimits must
use the same indexing universe. -/
theorem reflectsIsomorphisms_presentableLeftFunctors_pre {A : SSet.{u}} {C : QCat.{u}}
    (D : QCat.{u}) {κ : Cardinal.{w}} (i : A ⟶ C.obj)
    (hi : GeneratesUnderCardinalFilteredColimits (Set.range (i.app (.op ⦋0⦌))) κ) :
    (mapHomotopyCategory ((presentableLeftFunctors.{w} C D).ι ≫
      (pre i).app D.obj)).ReflectsIsomorphisms := by
  apply hi.reflectsIsomorphisms_pre i
  intro x
  obtain ⟨F, hF⟩ := (SimplicialCategory.homEquiv' C D).surjective x.val
  rw [QCat.homEquiv'_eq] at hF
  have hf : QCat.preservesSmallColimits.{w} F :=
    (QCat.mem_functorsOfProperty_iff QCat.preservesSmallColimits.{w} F).1
      (hF.symm ▸ x.property)
  change PreservesCardinalFilteredColimits (ihomObj₀Equiv C.obj D.obj x.val) κ
  rw [← hF, Equiv.apply_symm_apply]
  exact ⟨fun _ _ _ _ _ h _ hc ↦ hf h hc⟩

end SSet
