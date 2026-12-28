/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.Transport
import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Detection

/-!
# Fully faithful left adjoints from mapping spaces on generators

One can test the unit at an arbitrary vertex by mapping into it from generators.
If the right adjoint preserves the filtered colimits of the presentation, it is
enough to compare mapping spaces between pairs of generators to decide full
faithfulness of the left adjoint. Together with generation of the target by the
images this gives a criterion for categorical equivalence.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {κ : Cardinal.{w}} {S : Set (C.obj _⦋0⦌)} (hS : GeneratesUnderCardinalFilteredColimits S κ)

include hS

/-- The unit at a vertex is invertible exactly when the left adjoint induces
equivalences on mapping spaces into that vertex from all generators. -/
theorem isIso_unit_app_iff_map_from_generators (y : C.obj _⦋0⦌) :
    IsIso (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk y)) ↔
      ∀ x ∈ S, IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.hom) := by
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  have he : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk y) =
      HomotopyCategory.homMk (H.component y) := by
    rw [adj.mapHomotopyCategory_unit]
    erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, ← hH]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans
      (Homotopy.homotopyCategoryMap₂_homotopyClass₂_app (f := 𝟙 C) (g := F ≫ G) H y))
  erw [he, ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  constructor
  · intro hy x _
    apply (adj.isIso_restrictionClass_unit_iff H hH x y).1
    apply (slice.rlp_map_iff_forall_isIso_restrictionClass _ _).1
    exact (Edge.isEquivalence_iff_rlp_slice_map _).1 hy
  · intro h
    exact hS.isEquivalence_of_isIso_restrictionClass _ fun x hx ↦
      (adj.isIso_restrictionClass_unit_iff H hH x y).2 (h x hx)

variable [SSet.PreservesCardinalFilteredColimits G.hom κ]

include adj

/-- A left adjoint whose right adjoint preserves the given filtered colimits
is fully faithful if and only if it induces equivalences on the mapping spaces
between generators. -/
theorem isFullyFaithful_left_iff_map_on_generators :
    SSet.IsFullyFaithful F.hom ↔ ∀ y ∈ S, ∀ x ∈ S,
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.hom) := by
  rw [adj.isFullyFaithful_left_iff_isIso_unit_on_generators hS]
  exact forall_congr' fun y ↦ forall_congr' fun _ ↦ adj.isIso_unit_app_iff_map_from_generators hS y

/-- A left adjoint whose right adjoint preserves the given filtered colimits
is an equivalence exactly when it preserves the mapping spaces between generators
and their images generate the target. -/
theorem isCategoricalEquivalence_left_iff_map_on_generators :
    QCat.IsCategoricalEquivalence F ↔
      (∀ y ∈ S, ∀ x ∈ S, IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.hom)) ∧
        GeneratesUnderCardinalFilteredColimits ((fun x ↦ F.hom.app _ x) '' S) κ := by
  rw [adj.isCategoricalEquivalence_left_iff_of_generates hS,
    ← adj.isFullyFaithful_left_iff_isIso_unit_on_generators hS,
    adj.isFullyFaithful_left_iff_map_on_generators hS]

end CategoryTheory.Bicategory.Adjunction
