/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Conservative
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Detection of natural equivalences on generators

Restriction to a generating family detects equivalences between functors that
preserve the filtered colimits used in the presentations. This does not require
the generators to be compact. The test is formulated both for edges of the
functor quasicategory and for 2-cells in the bicategory of quasicategories.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.5.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}}

section

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f g : C ⟶ D}

/-- Invertibility of a component is invariant under equivalence of vertices. -/
theorem Homotopy.isEquivalence_component_iff_of_iso (H : Homotopy f g)
    {x y : C _⦋0⦌} (i : mk x ≅ mk y) :
    (H.component x).IsEquivalence ↔ (H.component y).IsEquivalence := by
  let X : QCat := ⟨C, inferInstance⟩
  let Y : QCat := ⟨D, inferInstance⟩
  let F : X ⟶ Y := ⟨f⟩
  let G : X ⟶ Y := ⟨g⟩
  have h := NatTrans.isIso_app_iff_of_iso
    (QCat.homotopyCategoryMap₂ (homotopyClass₂ (f := F) (g := G) H)).toNatTrans i
  rw [homotopyCategoryMap₂_homotopyClass₂_app, homotopyCategoryMap₂_homotopyClass₂_app] at h
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).trans
    (h.trans (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).symm)

namespace GeneratesUnderCardinalFilteredColimits

variable {S : Set (C _⦋0⦌)} (hS : GeneratesUnderCardinalFilteredColimits S κ)
    [PreservesCardinalFilteredColimits f κ] [PreservesCardinalFilteredColimits g κ]

include hS

/-- Equivalence on the generators propagates to every object by taking colimits. -/
theorem isEquivalence_component (H : Homotopy f g)
    (h : ∀ x ∈ S, (H.component x).IsEquivalence) (x : C _⦋0⦌) :
    (H.component x).IsEquivalence := by
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff S κ).1 hS x
  apply (H.isEquivalence_component_iff_of_iso i).2
  exact H.isEquivalence_component_of_isColimit_map c (fun k ↦ h _ (hp k))
    (PreservesCardinalFilteredColimits.isColimit_map κ (Category.id_comp _) hc)
    (PreservesCardinalFilteredColimits.isColimit_map κ (Category.id_comp _) hc)

/-- An edge between filtered-colimit-preserving functors is an equivalence
precisely when its components on the generators are equivalences. -/
theorem isEquivalence_iff (H : Homotopy f g) :
    ((ihomEdgeEquiv f g).symm H).IsEquivalence ↔ ∀ x ∈ S, (H.component x).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  have h : (∀ x, (H.component x).IsEquivalence) ↔ ∀ x ∈ S, (H.component x).IsEquivalence :=
    ⟨fun h x _ ↦ h x, hS.isEquivalence_component H⟩
  simpa only [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using h

end GeneratesUnderCardinalFilteredColimits

end

namespace GeneratesUnderCardinalFilteredColimits

open Bicategory

variable {C D : QCat.{u}} {F G : C ⟶ D}
    [PreservesCardinalFilteredColimits F.hom κ] [PreservesCardinalFilteredColimits G.hom κ]

/-- A 2-cell between filtered-colimit-preserving functors is invertible exactly
when its induced maps on the generators are isomorphisms. -/
theorem isIso_iff {S : Set (C.obj _⦋0⦌)} (hS : GeneratesUnderCardinalFilteredColimits S κ)
    (α : F ⟶ G) :
    IsIso α ↔ ∀ x ∈ S, IsIso ((QCat.homotopyCategoryMap₂ α).toNatTrans.app (mk x)) := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  rw [Homotopy.isIso_homotopyClass₂_iff, hS.isEquivalence_iff H]
  simp only [Homotopy.homotopyCategoryMap₂_homotopyClass₂_app,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  rfl

/-- Restriction along a functor with generating image detects invertible
2-cells between filtered-colimit-preserving functors. -/
theorem isIso_whiskerLeft_iff {A : QCat.{u}} (i : A ⟶ C)
    (hi : GeneratesUnderCardinalFilteredColimits (Set.range (i.hom.app (.op ⦋0⦌))) κ)
    (α : F ⟶ G) : IsIso (i ◁ α) ↔ IsIso α := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  rw [Homotopy.isIso_homotopyClass₂_iff, hi.isEquivalence_iff H,
    ← Homotopy.homotopyClass₂_precomp]
  erw [Homotopy.isIso_homotopyClass₂_iff_forall (f := i ≫ F) (g := i ≫ G)]
  rw [Set.forall_mem_range]
  exact forall_congr' fun x ↦
    Edge.isEquivalence_iff_of_edge_eq (congrArg Edge.edge (H.component_precomp i.hom x))

end GeneratesUnderCardinalFilteredColimits

end SSet
