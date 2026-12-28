/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndDetection.FullyFaithful

/-!
# Equivalence from a square of generating functors

A left adjoint which carries one generating family to another by an
equivalence is itself an equivalence if the right adjoint preserves the
filtered colimits used to generate. The comparison square need commute only
up to natural equivalence. The families may have arbitrary indexing
quasicategories.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace SSet.QCat

/-- A categorical equivalence induces weak homotopy equivalences on all
mapping spaces, in the simplicial homotopy formulation. -/
theorem IsCategoricalEquivalence.isWeakHomotopyEquivalence_map {C D : QCat.{u}}
    {F : C ⟶ D} (hF : IsCategoricalEquivalence F) (x y : C.obj _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.hom) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence F).1 hF
  have := e.adj.isIso_unit_iff.1 (by change IsIso e.unit.hom; infer_instance)
  exact (e.adj.isIso_unit_app_iff_map_from_generators
    (generatesUnderCardinalFilteredColimits_univ C.obj Cardinal.aleph0.{0}) y).1
    (NatIso.isIso_app_of_isIso _ _) x (Set.mem_univ _)

end SSet.QCat

namespace CategoryTheory.Bicategory.Adjunction

variable {A B C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {κ : Cardinal.{w}} [SSet.PreservesCardinalFilteredColimits G.hom κ]
    (i : A ⟶ C) (hi : GeneratesUnderCardinalFilteredColimits (Set.range (i.hom.app (.op ⦋0⦌))) κ)
    (mi : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y i.hom))

include adj hi mi

/-- Full faithfulness of a left adjoint can be tested on its composite
with a functor exhibiting a full generating family. -/
theorem isFullyFaithful_left_iff_map_comp :
    SSet.IsFullyFaithful F.hom ↔
      ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y (i.hom ≫ F.hom)) := by
  rw [adj.isFullyFaithful_left_iff_map_on_generators hi]
  simp only [Set.forall_mem_range, rightMappingSpace.map_comp]
  constructor
  · intro h x y
    have := mi x y
    have := h y x
    infer_instance
  · intro h y x
    have := mi x y
    have := h x y
    exact IsWeakHomotopyEquivalence.of_precomp (rightMappingSpace.map x y i.hom) _

/-- An equivalence of full generating families extends to a categorical
equivalence when realized by a left adjoint with filtered-colimit-preserving
right adjoint. The two composites can be naturally equivalent. -/
theorem isCategoricalEquivalence_left_of_generatingSquare (j : B ⟶ D)
    (hj : GeneratesUnderCardinalFilteredColimits (Set.range (j.hom.app (.op ⦋0⦌))) κ)
    (mj : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y j.hom))
    {L : A ⟶ B} (hL : QCat.IsCategoricalEquivalence L) (e : i ≫ F ≅ L ≫ j) :
    QCat.IsCategoricalEquivalence F := by
  obtain ⟨α, hα⟩ := QCat.exists_isEquivalence_of_iso e
  have hf : SSet.IsFullyFaithful F.hom := by
    apply (adj.isFullyFaithful_left_iff_map_comp i hi mi).2
    intro x y
    have h := rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence hα x y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    apply h.2
    change IsWeakHomotopyEquivalence (rightMappingSpace.map x y (L.hom ≫ j.hom))
    rw [rightMappingSpace.map_comp]
    have := hL.isWeakHomotopyEquivalence_map x y
    have := mj (L.hom.app _ x) (L.hom.app _ y)
    infer_instance
  apply (adj.isCategoricalEquivalence_left_iff_of_isFullyFaithful hj).2
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, a, ha⟩ := hL.exists_isEquivalence y
  let H := ihomEdgeEquiv _ _ α
  have he : (H.component x).IsEquivalence := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff]
    simpa only [H, Equiv.symm_apply_apply] using hα.map (evalAt x D.obj)
  let a₁ := @asIso _ _ _ _ _ he.isIso_homotopyCategoryHomMk
  let a₂ := @asIso _ _ _ _ _ (ha.map j.hom).isIso_homotopyCategoryHomMk
  exact ⟨HomotopyCategory.mk (i.hom.app _ x),
    ⟨a₁ ≪≫ a₂⟩⟩

end CategoryTheory.Bicategory.Adjunction
