/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PresentationInduction

/-!
# Tensor products preserving colimits on full subcategories

Let `C` be a symmetric monoidal quasicategory whose tensor product preserves colimits of given
shapes in each variable. Let `P` be a property of objects of `C` that is closed under equivalences,
the tensor product and colimits of these shapes. We prove that the tensor product of the full
subcategory on `P` preserves the colimits in each variable.

## Main results

* `SSet.IsCoCartesianPushforward.of_comp_fullSubcategory_ι`: pushforwards in the full subcategory.
* `SSet.PreservesTensorColimits.fullSubcategory`: the restriction of a tensor product that preserves
  colimits.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.2.1.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SSet.SymmetricMonoidal

namespace SSet

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
  {P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop}

/-- Pushforwards of families of objects of the full subcategory can be computed in the ambient
quasicategory. -/
lemma IsCoCartesianPushforward.of_comp_fullSubcategory_ι {T : SSet.{u}}
    {s t : (nerve FinPointed.{u}) _⦋0⦌} {e : Edge s t} {f : T ⟶ (fullSubcategory q P : SSet)}
    {g : T ⟶ (fiber ((fullSubcategory q P).ι ≫ q) t : SSet)}
    (h : IsCoCartesianPushforward q e (f ≫ (fullSubcategory q P).ι)
      (g ≫ fiber.map (fullSubcategory q P).ι rfl t)) :
    IsCoCartesianPushforward ((fullSubcategory q P).ι ≫ q) e f g := by
  obtain ⟨H, hH, hc⟩ := h
  have hg : (g ≫ fiber.map (fullSubcategory q P).ι rfl t) ≫ (fiber q t).ι =
      (g ≫ (fiber _ t).ι) ≫ (fullSubcategory q P).ι := by
    simp
  have hr {Z : SSet.{u}} (k : Z ⟶ (fullSubcategory q P : SSet)) :
      Subcomplex.range (k ≫ (fullSubcategory q P).ι) ≤ fullSubcategory q P := by
    refine (Subfunctor.range_comp_le _ _).trans ?_
    simp
  have hQ := fullSubcategory_eq_fullEnhancedSubcategory q P
  have hle : Subcomplex.range H.h ≤ fullSubcategory q P :=
    ((range_cylinder_le_fullEnhancedSubcategory_iff _ H.h).2
      ⟨(congrArg Subcomplex.range H.h₀).le.trans ((hr f).trans hQ.le),
        (congrArg Subcomplex.range (H.h₁.trans hg)).le.trans ((hr _).trans hQ.le)⟩).trans hQ.ge
  let h' := Subcomplex.lift H.h hle
  have hh' : h' ≫ (fullSubcategory q P).ι = H.h := Subcomplex.lift_ι _ _
  refine ⟨.mk' h' ?_ ?_, ?_, fun x ↦ ?_⟩
  · rw [← cancel_mono (fullSubcategory q P).ι, Category.assoc, hh', H.h₀]
  · rw [← cancel_mono (fullSubcategory q P).ι, Category.assoc, hh', H.h₁, hg]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hh').trans hH)
  · refine isCoCartesian_of_map_fullSubcategory_ι ((hc x).of_edge_eq ?_)
    refine .trans ?_ (Edge.map_edge _ _).symm
    refine .trans ?_ (yonedaEquiv_comp _ _)
    exact congrArg yonedaEquiv ((congrArg (_ ≫ ·) hh'.symm).trans (Category.assoc _ _ _).symm)

variable {ι : Type w'} {K : ι → SSet.{u}} [CoCartesianFibration q]

/-- The inclusion of the fibers over `⟨1⟩` reflects and preserves colimit cocones. -/
private lemma isColimitCocone_comp_fiberMap_iff (hP : IsClosedUnderEquivalences P)
    (hK : PreservesColimitsOfShapes K
      ((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P).ι) {i : ι}
    (φ : join (K i) Δ[0] ⟶ (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet)) :
    IsColimitCocone (φ ≫ fiber.map (fullSubcategory q P).ι rfl _) ↔ IsColimitCocone φ := by
  let e := fiberFullSubcategoryIso q P hP
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  have : Quasicategory (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet) :=
    inferInstance
  have he : e.hom ≫ Subcomplex.ι _ = fiber.map (fullSubcategory q P).ι rfl _ :=
    fiberFullSubcategoryIso_hom_ι hP
  have hiso {A B : QCat.{u}} (e : A.obj ≅ B.obj) : PreservesColimitsOfShapes K e.hom :=
    (@QCat.IsCategoricalEquivalence.of_isIso A B (ObjectProperty.homMk e.hom)
      ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ e.hom_inv_id,
        ObjectProperty.hom_ext _ e.inv_hom_id⟩).preservesColimitsOfShapes K
  let A : QCat.{u} := ⟨fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex, this⟩
  let B : QCat.{u} :=
    ⟨(fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P, inferInstance⟩
  rw [← he, ← Category.assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ hK i _ (hiso (A := A) (B := B) e i φ h)⟩
  have h' := hiso (A := B) (B := A) e.symm i _
    (isColimitCocone_of_comp_fullEnhancedSubcategory_ι P _ h)
  refine (congrArg IsColimitCocone ?_).mp h'
  exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) e.hom_inv_id).trans (Category.comp_id φ))

/-- **Tensor products on full subcategories preserve colimits.** -/
theorem PreservesTensorColimits.fullSubcategory (h : PreservesTensorColimits K q)
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P)
    (hK : PreservesColimitsOfShapes K
      ((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P).ι) :
    PreservesTensorColimits K ((fullSubcategory q P).ι ≫ q) := by
  intro a
  let j : (fiber ((SymmetricMonoidal.fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet) ⟶
    (fiber q (FinPointed.mk 1).vertex : SSet) :=
      fiber.map (SymmetricMonoidal.fullSubcategory q P).ι rfl _
  let e := fiberFullSubcategoryIso q P hP
  have he : e.hom ≫ Subcomplex.ι _ = j := fiberFullSubcategoryIso_hom_ι hP
  have hj (x) : P (j.app _ x) := by
    rw [← he]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (e.hom.app _ x).property
  obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := h (j.app _ a)
  -- The family of pairs lies in the full subcategory.
  have hs (x) : (j ≫ s).app _ x ∈ (SymmetricMonoidal.fullSubcategory q P).obj (op ⦋0⦌) := by
    refine mem_fullSubcategory_of_forall_ρ (n := .mk 2) hP
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀.comp_eq _) (j.app _ x)) fun i ↦ ?_
    match i with
    | (0 : Fin 2) =>
      obtain ⟨c, hc, hc'⟩ := h₀.exists_edge (j.app _ x)
      exact ⟨_, c, hc, hc', (congrArg P (congrArg Prod.snd
        (lift_id_const_app_zero (j.app _ a) (j.app _ x)))).mpr (hj a)⟩
    | (1 : Fin 2) =>
      obtain ⟨c, hc, hc'⟩ := h₁.exists_edge (j.app _ x)
      exact ⟨_, c, hc, hc', hj x⟩
  -- The tensor products lie in the full subcategory.
  have ht' (x) : P ((j ≫ t).app _ x) := by
    obtain ⟨c, hc, hc'⟩ := h₂.exists_edge (j.app _ x)
    have := isTensorClosed_iff.1 hT (hs x) c hc
      ((nerve.morphismProperty_edge_hom_iff FinPointed.active hc').2
        ((FinPointed.active_iff _).2 (FinPointed.isActive_fold _))) (fiber.app_coe_obj₀ q _)
    rwa [show fiber.basePoint q (fiber.app_coe_obj₀ q _) = (j ≫ t).app _ x from
      Subtype.ext (fiber.coe_basePoint _ _)] at this
  let s' := Subcomplex.lift (j ≫ s) ((range_le_fullSubcategory_iff_forall_mem _).2 hs)
  have hs' : s' ≫ (SymmetricMonoidal.fullSubcategory q P).ι = j ≫ s := Subcomplex.lift_ι _ _
  let t' := Subcomplex.lift (j ≫ t) ((range_le_fullEnhancedSubcategory_iff P _).2 ht') ≫ e.inv
  have ht'' : t' ≫ j = j ≫ t := by
    have h : e.inv ≫ j = Subcomplex.ι _ := by rw [← he, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Subcomplex.lift_ι _ _))
  refine ⟨s', t', .of_comp_fullSubcategory_ι ?_, .of_comp_fullSubcategory_ι ?_,
    .of_comp_fullSubcategory_ι ?_, fun i φ hφ ↦ ?_⟩
  · have := h₀.precomp j
    rwa [← hs', comp_const, ← const_comp] at this
  · have := h₁.precomp j
    rwa [← hs', Category.comp_id, ← Category.id_comp j] at this
  · have := h₂.precomp j
    rwa [← hs', ← ht''] at this
  · refine (isColimitCocone_comp_fiberMap_iff hP hK _).1 ?_
    have := ht i _ ((isColimitCocone_comp_fiberMap_iff hP hK _).2 hφ)
    refine (congrArg IsColimitCocone ?_).mp this
    exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) ht''.symm).trans
      (Category.assoc _ _ _).symm)

end SSet

end
