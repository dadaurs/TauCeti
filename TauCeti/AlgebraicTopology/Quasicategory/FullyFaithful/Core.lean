/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Core

/-!
# Fully faithful functors and cores

A categorical equivalence of quasicategories induces a weak homotopy equivalence of their maximal
Kan complexes. More generally, a fully faithful functor induces weak homotopy equivalences between
the maximal Kan complexes of full subcategories whose objects correspond to each other.

## Main results

* `SSet.core.exists_homotopy`: naturally equivalent maps from a Kan complex to a quasicategory are
  homotopic as maps to the core.
* `SSet.QCat.IsCategoricalEquivalence.isWeakHomotopyEquivalence_core_map`.
* `SSet.isWeakHomotopyEquivalence_of_inf_core`: the statement for full
  subcategories.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.5.
* J. Lurie, *Kerodon*, §4.4.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {X Y T : SSet.{u}}

/-- **Homotopies to the core.** Two maps from a Kan complex to the core of a quasicategory are
homotopic if they are naturally equivalent as maps to the quasicategory. -/
theorem core.exists_homotopy [KanComplex T] [Quasicategory X] {a b : T ⟶ X.core}
    {α : Edge ((ihomObj₀Equiv _ _).symm (a ≫ X.core.ι)) ((ihomObj₀Equiv _ _).symm (b ≫ X.core.ι))}
    (hα : α.IsEquivalence) : ∃ H : Homotopy a b, H.h ≫ X.core.ι =
      (ihomEdgeEquiv _ _ α).h := by
  let H := ihomEdgeEquiv _ _ α
  let c : Δ[1] ⟶ ((ihom T).obj X).core := Subcomplex.lift (yonedaEquiv.symm α.edge)
    ((range_le_core_iff_isEquivalence_yonedaEquiv _).2 (by
      rw [Equiv.apply_symm_apply]
      exact (Edge.isEquivalence_mk'_edge_iff α).2 hα))
  have hH : H.h = T ◁ c ≫ T ◁ ((ihom T).obj X).core.ι ≫ (ihom.ev T).app X := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.lift_ι]
    exact ihomEdgeEquiv_apply_h _ _ _
  have h : Subcomplex.range H.h ≤ X.core := by
    rw [hH]
    refine (Subfunctor.range_comp_le _ _).trans ((range_le_core_iff _).2 fun y ↦ ?_)
    refine ((Edge.isEquivalence_tensor_iff (Edge.mk' (X := T ⊗ ((ihom T).obj X).core) y)).2
      ⟨?_, ?_⟩).mk'_app _
    · exact Edge.isEquivalence_of_kanComplex _
    · exact Edge.isEquivalence_of_kanComplex _
  refine ⟨.mk' (Subcomplex.lift H.h h) ?_ ?_, Subcomplex.lift_ι H.h h⟩
  · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι]
    exact H.h₀
  · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι]
    exact H.h₁

/-- A categorical equivalence induces a weak homotopy equivalence of cores. -/
theorem QCat.IsCategoricalEquivalence.isWeakHomotopyEquivalence_core_map {X Y : QCat.{u}}
    {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) :
    IsWeakHomotopyEquivalence (core.map f.hom) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  have h {Z : QCat.{u}} {k : Z ⟶ Z} (θ : k ≅ 𝟙 Z) :
      Nonempty (Homotopy (core.map k.hom) (𝟙 (Z.obj.core : SSet))) := by
    obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso θ
    obtain ⟨H, -⟩ := core.exists_homotopy (a := core.map k.hom) (b := 𝟙 (Z.obj.core : SSet))
      (α := (α.map ((pre Z.obj.core.ι).app Z.obj)).ofEq
        ((pre_app_app_ihomObj₀Equiv_symm _ _).trans (congrArg _ (core.map_ι _).symm))
        ((pre_app_app_ihomObj₀Equiv_symm _ _).trans (congrArg _ (Category.comp_id _))))
        ((Edge.isEquivalence_ofEq_iff _ _).2 (hα.map _))
    exact ⟨H⟩
  obtain ⟨H₁⟩ := h e.unit.symm
  obtain ⟨H₂⟩ := h e.counit
  exact .of_homotopy _ (g := core.map e.inv.hom)
    ((core.map_comp e.hom.hom e.inv.hom) ▸ H₁) ((core.map_comp e.inv.hom e.hom.hom) ▸ H₂)

/-- The core of a full subcategory is its intersection with the core. -/
noncomputable def fullEnhancedSubcategory.coreIsoInf [Quasicategory X] (P : X _⦋0⦌ → Prop) :
    ((X.fullEnhancedSubcategory P : SSet).core : SSet) ≅
      (X.fullEnhancedSubcategory P ⊓ X.core : X.Subcomplex) where
  hom := Subcomplex.lift ((X.fullEnhancedSubcategory P : SSet).core.ι ≫
    (X.fullEnhancedSubcategory P).ι) (le_inf
      ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)
        (range_le_core_of_kanComplex _))
  inv := Subcomplex.lift (Subcomplex.homOfLE inf_le_left) ((range_le_core_iff _).2 fun y ↦
    (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P _).1
      ((Edge.isEquivalence_iff_of_edge_eq rfl).1
        ((Edge.edge_mem_core_iff (Edge.mk' y.val)).1 y.property.2)))
  hom_inv_id := rfl
  inv_hom_id := rfl

open modelCategoryQuillen in
instance [Quasicategory X] (P : X _⦋0⦌ → Prop) :
    KanComplex (X.fullEnhancedSubcategory P ⊓ X.core : X.Subcomplex) :=
  HomotopicalAlgebra.isFibrant_of_fibration (fullEnhancedSubcategory.coreIsoInf P).inv

/-- An equivalence between objects of a full subcategory is an edge of its maximal Kan complex. -/
lemma nonempty_edge_inf_core {P : X _⦋0⦌ → Prop}
    {x y : (X.fullEnhancedSubcategory P ⊓ X.core : X.Subcomplex).obj (Opposite.op ⦋0⦌)}
    (e : Edge x.val y.val) (he : e.IsEquivalence) :
    Nonempty (Edge (X := (X.fullEnhancedSubcategory P ⊓ X.core : X.Subcomplex)) x y) :=
  ⟨.mk ⟨e.edge, (Edge.mem_fullEnhancedSubcategory_obj_iff _ e).2
    ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property.1,
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 y.property.1⟩,
    (Edge.edge_mem_core_iff e).2 he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

/-- **Fully faithful functors and maximal Kan complexes.** Let `f : X ⟶ Y` be a functor of
quasicategories, let `P` and `Q` be properties of the objects of `X` and `Y`, and suppose that `f`
is fully faithful on the objects satisfying `P` and that the objects of `Y` satisfying `Q` are up to
equivalence the images of the objects of `X` satisfying `P`. Then `f` induces a weak homotopy
equivalence of the maximal Kan complexes of the corresponding full subcategories. -/
theorem isWeakHomotopyEquivalence_of_inf_core [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (hf : ∀ x y, P x → P y → IsWeakHomotopyEquivalence (rightMappingSpace.map x y f))
    {f' : ((X.fullEnhancedSubcategory P ⊓ X.core : X.Subcomplex) : SSet) ⟶
      (Y.fullEnhancedSubcategory Q ⊓ Y.core : Y.Subcomplex)}
    (hf' : f' ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ f) (hPQ : ∀ x, P x → Q (f.app _ x))
    (hQ : ∀ y, Q y → ∃ x, P x ∧ ∃ e : Edge (f.app _ x) y, e.IsEquivalence) :
    IsWeakHomotopyEquivalence f' := by
  let X' : QCat := ⟨X.fullEnhancedSubcategory P, inferInstance⟩
  let Y' : QCat := ⟨Y.fullEnhancedSubcategory Q, inferInstance⟩
  let g : X'.obj ⟶ Y'.obj := Subcomplex.lift ((X.fullEnhancedSubcategory P).ι ≫ f)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
      hPQ _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property))
  have hg : g ≫ (Y.fullEnhancedSubcategory Q).ι = (X.fullEnhancedSubcategory P).ι ≫ f :=
    Subcomplex.lift_ι _ _
  have h : QCat.IsCategoricalEquivalence (X := X') (Y := Y') (ObjectProperty.homMk g) := by
    refine (QCat.isCategoricalEquivalence_iff _).2 ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
    · have : IsWeakHomotopyEquivalence (rightMappingSpace.map
          ((X.fullEnhancedSubcategory P).ι.app _ x) ((X.fullEnhancedSubcategory P).ι.app _ y) f) :=
        hf x.val y.val ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
          ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 y.property)
      have h' : IsWeakHomotopyEquivalence (rightMappingSpace.map x y
          (g ≫ (Y.fullEnhancedSubcategory Q).ι)) := by
        have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι P x y
        rw [hg, rightMappingSpace.map_comp]
        exact .comp _ _
      have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι Q (g.app _ x) (g.app _ y)
      rw [rightMappingSpace.map_comp] at h'
      change IsWeakHomotopyEquivalence (rightMappingSpace.map x y g)
      exact .of_postcomp _ (rightMappingSpace.map (g.app _ x) (g.app _ y)
        (Y.fullEnhancedSubcategory Q).ι)
    · obtain ⟨x, hx, e, he⟩ := hQ y.val
        ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 y.property)
      let x' : X'.obj _⦋0⦌ := ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hx⟩
      let e' : Edge (g.app _ x') y := .mk ⟨e.edge, (Edge.mem_fullEnhancedSubcategory_obj_iff _ e).2
        ⟨hPQ _ hx, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 y.property⟩⟩
          (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
      exact ⟨x', e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff Q e').1
        ((Edge.isEquivalence_iff_of_edge_eq rfl).1 he)⟩
  have := h.isWeakHomotopyEquivalence_core_map
  have hf' : f' = (fullEnhancedSubcategory.coreIsoInf P).inv ≫ core.map g ≫
      (fullEnhancedSubcategory.coreIsoInf Q).hom := by
    rw [← cancel_mono (Subcomplex.ι _), hf']
    have h₁ : (fullEnhancedSubcategory.coreIsoInf Q).hom ≫
        (Y.fullEnhancedSubcategory Q ⊓ Y.core).ι = (Y.fullEnhancedSubcategory Q : SSet).core.ι ≫
          (Y.fullEnhancedSubcategory Q).ι := rfl
    have h₂ : (fullEnhancedSubcategory.coreIsoInf P).inv ≫
        (X.fullEnhancedSubcategory P : SSet).core.ι ≫ (X.fullEnhancedSubcategory P).ι =
          (X.fullEnhancedSubcategory P ⊓ X.core).ι := rfl
    rw [Category.assoc, Category.assoc, h₁, core.map_ι_assoc, hg, ← h₂, Category.assoc,
      Category.assoc]
  rw [hf']
  have : IsWeakHomotopyEquivalence (core.map g) := this
  infer_instance

end SSet

end
