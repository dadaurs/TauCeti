/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise

/-!
# Accessibility and objectwise filtered colimits

Filtered colimits in a functor quasicategory are computed objectwise whenever
they exist in the target. This gives a criterion for accessibility of a functor
with values in a diagram category. If the indexing shape has a small type of
vertices, the accessibility cardinals of the components admit a common bound.
-/

public section

universe w u

open CategoryTheory Simplicial MonoidalClosed

namespace SSet

variable {C D S T : SSet.{u}} {κ : Cardinal.{w}} [Quasicategory C]

/-- A diagram quasicategory has the cardinal-filtered colimits that the target has. -/
instance hasCardinalFilteredColimits_ihom [C.HasCardinalFilteredColimits κ] :
    HasCardinalFilteredColimits ((ihom S).obj C) κ where
  exists_isColimit _ _ _ _ :=
    coslice.exists_isColimit_of_forall_evalAt fun _ ↦
      HasCardinalFilteredColimits.exists_isColimit κ _

/-- Evaluation at a vertex preserves the cardinal-filtered colimits of the target. -/
instance preservesCardinalFilteredColimits_evalAt [C.HasCardinalFilteredColimits κ]
    (s : S _⦋0⦌) : PreservesCardinalFilteredColimits (evalAt s C) κ where
  isColimit_map _ _ _ p q h c hc := by
    obtain rfl : p ≫ evalAt s C = q := by simpa using h
    exact (coslice.isColimit_iff_forall_evalAt
      (fun _ ↦ HasCardinalFilteredColimits.exists_isColimit κ _) c).1 hc s

/-- Evaluation detects preservation of filtered colimits even without assuming
that the target has these colimits. -/
theorem preservesCardinalFilteredColimits_of_forall_evalAt (F : D ⟶ (ihom S).obj C)
    (h : ∀ s : S _⦋0⦌, PreservesCardinalFilteredColimits (F ≫ evalAt s C) κ) :
    PreservesCardinalFilteredColimits F κ where
  isColimit_map _ _ _ p q hq c hc := by
    refine coslice.isColimit_of_forall_evalAt _ fun s ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    simp only [coslice.map_comp, Category.id_comp]
    exact (h s).isColimit_map (by simp [← hq]) hc

/-- Objectwise criterion at a fixed cardinal. -/
theorem preservesCardinalFilteredColimits_iff_forall_evalAt [C.HasCardinalFilteredColimits κ]
    (F : D ⟶ (ihom S).obj C) :
    PreservesCardinalFilteredColimits F κ ↔
      ∀ s : S _⦋0⦌, PreservesCardinalFilteredColimits (F ≫ evalAt s C) κ :=
  ⟨fun _ _ ↦ inferInstance, preservesCardinalFilteredColimits_of_forall_evalAt F⟩

/-- Restriction of diagrams preserves cardinal-filtered colimits. -/
instance preservesCardinalFilteredColimits_pre_app [C.HasCardinalFilteredColimits κ]
    (p : T ⟶ S) : PreservesCardinalFilteredColimits ((pre p).app C) κ :=
  preservesCardinalFilteredColimits_of_forall_evalAt _ fun t ↦ by
    rw [pre_app_comp_evalAt]
    infer_instance

/-- Postcomposition by a functor preserving cardinal-filtered colimits preserves them. -/
instance preservesCardinalFilteredColimits_ihom_map [Quasicategory D]
    [C.HasCardinalFilteredColimits κ] (F : C ⟶ D) [PreservesCardinalFilteredColimits F κ] :
    PreservesCardinalFilteredColimits ((ihom S).map F) κ :=
  preservesCardinalFilteredColimits_of_forall_evalAt _ fun s ↦ by
    rw [ihom_map_evalAt]
    infer_instance

/-- A small family of accessible functors admits one common regular cardinal
above any prescribed bound. -/
theorem IsAccessibleFunctor.exists_common_cardinal {ι : Type*} [Small.{w} ι]
    {A B : ι → SSet.{u}} (F : ∀ i, A i ⟶ B i)
    (h : ∀ i, IsAccessibleFunctor.{w} (F i)) (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧
      ∀ i, PreservesCardinalFilteredColimits (F i) κ := by
  choose k _hk hp using fun i ↦ (h i).exists_cardinal
  obtain ⟨ν, hν⟩ := Cardinal.bddAbove_of_small (s := Set.range k)
  let ρ := μ ⊔ ν ⊔ Cardinal.aleph0
  refine ⟨Order.succ ρ, Order.lt_succ_of_le (le_sup_left.trans le_sup_left),
    Cardinal.isRegular_succ le_sup_right, fun i ↦ ?_⟩
  have := hp i
  exact .of_le (F i) ((hν (Set.mem_range_self i)).trans
    ((le_sup_right.trans le_sup_left).trans (Order.le_succ ρ)))

/-- To prove accessibility into a small diagram category it suffices to check
each evaluation separately, with possibly different accessibility cardinals. -/
theorem isAccessibleFunctor_of_forall_evalAt [Small.{w} (S _⦋0⦌)]
    (F : D ⟶ (ihom S).obj C) (h : ∀ s : S _⦋0⦌, IsAccessibleFunctor.{w} (F ≫ evalAt s C)) :
    IsAccessibleFunctor.{w} F := by
  obtain ⟨κ, -, hκ, hκ'⟩ := IsAccessibleFunctor.exists_common_cardinal
    (A := fun _ : S _⦋0⦌ ↦ D) (B := fun _ ↦ C) _ h 0
  exact ⟨κ, hκ, preservesCardinalFilteredColimits_of_forall_evalAt F hκ'⟩

/-- Objectwise accessibility for diagrams with a small type of vertices. -/
theorem isAccessibleFunctor_iff_forall_evalAt [Small.{w} (S _⦋0⦌)]
    (κ : Cardinal.{w}) [C.HasCardinalFilteredColimits κ] (F : D ⟶ (ihom S).obj C) :
    IsAccessibleFunctor.{w} F ↔ ∀ s : S _⦋0⦌, IsAccessibleFunctor.{w} (F ≫ evalAt s C) := by
  refine ⟨fun _ s ↦ ?_, isAccessibleFunctor_of_forall_evalAt F⟩
  have := PreservesCardinalFilteredColimits.isAccessibleFunctor (evalAt s C) κ
  infer_instance

/-- An accessible functor acts pointwise by an accessible functor on diagrams of
any shape when its source has sufficiently filtered colimits. -/
theorem IsAccessibleFunctor.ihom_map [Quasicategory D] (κ : Cardinal.{w})
    [C.HasCardinalFilteredColimits κ] (S : SSet.{u}) (F : C ⟶ D) [IsAccessibleFunctor.{w} F] :
    IsAccessibleFunctor.{w} ((ihom S).map F) := by
  obtain ⟨μ, h, hμ, hF⟩ := exists_isRegular_gt F κ
  have := HasCardinalFilteredColimits.of_le (C := C) h.le
  exact ⟨μ, hμ, inferInstance⟩

end SSet
