/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Representatives
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.SmallModel

/-!
# A small family representing all compact objects

At an accessibility cardinal the compact objects are retracts of a small family.
Local smallness bounds the possible idempotents, so the homotopy category of the
compact objects is essentially small. In particular, the compact quasicategory
has a small family of vertices meeting every equivalence class, and it is equivalent to a
quasicategory in the smaller universe.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory]

/-- Local smallness of mapping spaces implies local smallness of the homotopy category. -/
theorem IsLocallySmall.locallySmall_homotopyCategory (C : SSet.{u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] : CategoryTheory.LocallySmall.{w} C.HomotopyCategory where
  hom_small X Y := by
    induction X with | mk x => ?_
    induction Y with | mk y => ?_
    have := (IsLocallySmall.hasSmallSpaceModel.{w} x y).small_π₀
    exact small_of_injective (rightMappingSpace.π₀Equiv x y).symm.injective

private theorem essentiallySmall_of_retracts {D : Type*} [Category* D]
    [CategoryTheory.LocallySmall.{w} D] {ι : Type*} [Small.{w} ι] (s : ι → D)
    (h : ∀ x, ∃ i, Nonempty (Retract x (s i))) : EssentiallySmall.{w} D := by
  have htop : (ObjectProperty.ofObj s).retractClosure = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, r⟩ := h x
    exact ⟨_, ObjectProperty.ofObj_apply s i, r⟩
  rw [essentiallySmall_iff_objectPropertyEssentiallySmall_top, ← htop]
  infer_instance

private theorem nonempty_retract_of_map {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful] {x y : D}
    (h : Nonempty (Retract (F.obj x) (F.obj y))) : Nonempty (Retract x y) := by
  obtain ⟨r⟩ := h
  exact ⟨⟨F.preimage r.i, F.preimage r.r, F.map_injective (by simp)⟩⟩

/-- If every object of a full subcategory of a locally small quasicategory is a retract of a member
of a small set of objects of the subcategory, then the homotopy category of the subcategory is
essentially small. -/
theorem essentiallySmall_homotopyCategory_fullEnhancedSubcategory_of_retracts (C : SSet.{u})
    [C.Quasicategory] [IsLocallySmall.{w} C] {P : C _⦋0⦌ → Prop} (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ y ∈ S, P y) (h : ∀ x, P x → ∃ y ∈ S, Nonempty (Retract (mk x) (mk y))) :
    EssentiallySmall.{w} (C.fullEnhancedSubcategory P : SSet).HomotopyCategory := by
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} (C.fullEnhancedSubcategory P : SSet)
  let s : S → (C.fullEnhancedSubcategory P : SSet) _⦋0⦌ := fun y ↦ ⟨y.val,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 (hS _ y.property)⟩
  apply essentiallySmall_of_retracts (fun y ↦ HomotopyCategory.mk (s y))
  intro x
  induction x with | mk x => ?_
  obtain ⟨y, hy, r⟩ := h x.val ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
  exact ⟨⟨y, hy⟩, nonempty_retract_of_map
    (mapHomotopyCategory (C.fullEnhancedSubcategory P).ι) r⟩

/-- At an accessibility cardinal the homotopy category of compact objects is
essentially small in the indexing universe. -/
theorem IsCardinalAccessible.essentiallySmall_compactObjects (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    EssentiallySmall.{w} (C.compactObjects κ : SSet).HomotopyCategory := by
  obtain ⟨S, hS, hc, hg⟩ := exists_generators (C := C) (κ := κ)
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  rw [compactObjects_eq]
  exact essentiallySmall_homotopyCategory_fullEnhancedSubcategory_of_retracts C S hc
    fun x hx ↦ (hg.isCardinalCompact_iff hc x).1 hx

/-- A small family of vertices meets every equivalence class when the homotopy
category is essentially small. -/
theorem exists_small_representatives (C : SSet.{u}) [C.Quasicategory]
    [EssentiallySmall.{w} C.HomotopyCategory] :
    ∃ S : Set (C _⦋0⦌), Small.{w} S ∧
      ∀ x, ∃ y ∈ S, ∃ e : Edge x y, e.IsEquivalence := by
  let E := equivSmallModel.{w} C.HomotopyCategory
  let s := fun y ↦ objEquiv (E.inverse.obj y)
  refine ⟨Set.range s, inferInstance, fun x ↦ ⟨_, ⟨E.functor.obj (mk x), rfl⟩, ?_⟩⟩
  exact nonempty_iso_mk_iff.1 ⟨E.unitIso.app (mk x)⟩

/-- A locally small quasicategory with essentially small homotopy category is
categorically equivalent to a locally small quasicategory with a small set of vertices.
The higher simplices are shrunk in `SSet.exists_isCategoricalEquivalence_of_essentiallySmall`. -/
theorem exists_equivalence_small_vertices (C : SSet.{u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] [EssentiallySmall.{w} C.HomotopyCategory] :
    ∃ D : QCat.{u}, Small.{w} (D.obj _⦋0⦌) ∧ IsLocallySmall.{w} D.obj ∧
      Nonempty (Bicategory.Equivalence D (⟨C, inferInstance⟩ : QCat.{u})) := by
  obtain ⟨S, hS, h⟩ := exists_small_representatives.{w} C
  obtain ⟨e, _⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1
    (QCat.isCategoricalEquivalence_fullEnhancedSubcategory_ι (· ∈ S) h)
  exact ⟨⟨C.fullEnhancedSubcategory (· ∈ S), inferInstance⟩,
    small_of_injective (fullEnhancedSubcategory.verticesEquiv (· ∈ S)).injective,
    isLocallySmall_fullEnhancedSubcategory C (· ∈ S), ⟨e⟩⟩

/-- **Essentially small quasicategories have small models.** A locally `w`-small quasicategory with
essentially `w`-small homotopy category is categorically equivalent to a quasicategory in the
universe `w`. -/
theorem exists_isCategoricalEquivalence_of_essentiallySmall (C : SSet.{max w u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] [EssentiallySmall.{w} C.HomotopyCategory] :
    ∃ (L : SSet.{w}) (_ : Quasicategory L) (f : uliftFunctor.{u}.obj L ⟶ C),
      QCat.IsCategoricalEquivalence (X := ⟨uliftFunctor.{u}.obj L, inferInstance⟩)
        (Y := ⟨C, inferInstance⟩) (ObjectProperty.homMk f) := by
  obtain ⟨D, _, _, ⟨e⟩⟩ := exists_equivalence_small_vertices.{w} C
  obtain ⟨L, hL, f, hf⟩ := exists_isCategoricalEquivalence_uliftFunctor_obj.{w, u} D.obj
  exact ⟨L, hL, f ≫ e.hom.hom, hf.comp (g := e.hom)
    ((QCat.isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e, rfl⟩)⟩

/-- Compact objects at an accessibility cardinal form a quasicategory equivalent to one in the
universe of the accessibility cardinal. -/
theorem IsCardinalAccessible.exists_isCategoricalEquivalence_compactObjects (C : SSet.{max w u})
    [C.Quasicategory] (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    ∃ (L : SSet.{w}) (_ : Quasicategory L)
      (f : uliftFunctor.{u}.obj L ⟶ (C.compactObjects κ : SSet.{max w u})),
      QCat.IsCategoricalEquivalence (X := ⟨uliftFunctor.{u}.obj L, inferInstance⟩)
        (Y := ⟨C.compactObjects κ, inferInstance⟩) (ObjectProperty.homMk f) := by
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := essentiallySmall_compactObjects C κ
  have : IsLocallySmall.{w} (C.compactObjects κ : SSet) := by
    rw [compactObjects_eq]
    infer_instance
  exact exists_isCategoricalEquivalence_of_essentiallySmall _

/-- Compact objects at an accessibility cardinal admit a categorically equivalent
model with a small set of vertices and small mapping spaces. -/
theorem IsCardinalAccessible.exists_equivalence_compactObjects (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    ∃ D : QCat.{u}, Small.{w} (D.obj _⦋0⦌) ∧ IsLocallySmall.{w} D.obj ∧
      Nonempty (Bicategory.Equivalence D (⟨C.compactObjects κ, inferInstance⟩ : QCat.{u})) := by
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := essentiallySmall_compactObjects C κ
  have : IsLocallySmall.{w} (C.compactObjects κ : SSet) := by
    rw [compactObjects_eq]
    infer_instance
  exact exists_equivalence_small_vertices _

end SSet
