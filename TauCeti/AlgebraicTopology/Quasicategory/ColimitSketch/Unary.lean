/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Multilinear

/-!
# Multilinear functors of one variable

For a family `A` of simplicial sets indexed by a type with one element `i`, the space of multilinear
functors from `∏ A` to `D` is the space of functors from `A i` to `D` which preserve colimits of
the given shapes.

## Main definitions

* `SSet.unary A i D : (ihom (A i)).obj D ⟶ (ihom (piObj A)).obj D`: precomposition with the
  projection.

## Main results

* `SSet.unary_app_mem_multilinear_iff`.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {I : Type} (A : I → SSet.{u}) (i : I) (D : SSet.{u})

/-- Precomposition with a projection. -/
@[expose]
def unary : (ihom (A i)).obj D ⟶ (ihom (piObj A)).obj D where
  app n := ↾fun x ↦ show Functor.HomObj _ _ _ from
    { app c a := ↾fun z ↦ (x.app c a) (z i)
      naturality f a := by
        ext z
        exact ConcreteCategory.congr_hom (x.naturality f a) (z i) }

lemma unary_eq : unary A i D = (pre (piObj.proj A i)).app D := by
  rw [show (pre (piObj.proj A i)).app D =
    curry (piObj.proj A i ▷ _ ≫ (ihom.ev _).app D) by rw [← uncurry_pre, curry_uncurry]]
  ext n x
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext z
  exact congrArg (fun p : n ⟶ c ↦ x.app c p (z i)) (Category.comp_id a).symm

variable [Subsingleton I]

/-- The section of the projection from a product with one factor. -/
@[expose]
def piObj.unarySection : A i ⟶ piObj A :=
  piObj.lift fun j ↦ eqToHom (congrArg A (Subsingleton.elim i j))

lemma piObj.unarySection_proj : unarySection A i ≫ proj A i = 𝟙 _ := rfl

lemma piObj.proj_unarySection : proj A i ≫ unarySection A i = 𝟙 _ :=
  piObj.hom_ext fun j ↦ proj_eqToHom A (Subsingleton.elim i j)

instance : IsIso (unary A i D) := by
  rw [unary_eq]
  have : IsIso (pre (piObj.proj A i)) :=
    ⟨pre (piObj.unarySection A i),
      by rw [← pre_map, piObj.unarySection_proj, pre_id],
      by rw [← pre_map, piObj.proj_unarySection, pre_id]⟩
  infer_instance

variable {ι : Type w'} (K : ι → SSet.{u}) {A i D}

/-- Continuity in the only variable. -/
lemma isContinuous_pi_iff_of_subsingleton (f : A i ⟶ D) :
    (ColimitSketch.pi fun i ↦ .ofSSet K (A i)).IsContinuous (piObj.proj A i ≫ f) ↔
      PreservesColimitsOfShapes K f := by
  refine ⟨fun h k φ hφ ↦ ?_, ?_⟩
  · exact h k (φ ≫ piObj.unarySection A i)
      ⟨i, hφ, fun j hj ↦ (hj (Subsingleton.elim _ _)).elim⟩
  · rintro h k φ ⟨j, hj, -⟩
    obtain rfl := Subsingleton.elim i j
    exact h k _ hj

variable (A i) in
/-- The projection from a product with one factor is a local equivalence. -/
lemma isLocalEquivalence_proj : ColimitSketch.IsLocalEquivalence
    (X := .pi fun j ↦ .ofSSet K (A j)) (Y := .ofSSet K (A i)) (piObj.proj A i) := by
  let e : piObj A ≅ A i := ⟨piObj.proj A i, piObj.unarySection A i, piObj.proj_unarySection A i,
    piObj.unarySection_proj A i⟩
  refine ColimitSketch.IsLocalEquivalence.of_iso (X := .pi fun j ↦ .ofSSet K (A j))
    (Y := .ofSSet K (A i)) e ?_ fun k φ hφ ↦
      ⟨i, hφ, fun j hj ↦ (hj (Subsingleton.elim _ _)).elim⟩
  rintro k φ ⟨j, hj, -⟩
  obtain rfl := Subsingleton.elim i j
  exact hj

/-- A simplex of the function complex gives a multilinear functor of one variable if and only if it
lies in the maximal Kan complex and its vertices preserve colimits. -/
lemma unary_app_mem_multilinear_iff {n : SimplexCategoryᵒᵖ} (x : ((ihom (A i)).obj D).obj n) :
    (unary A i D).app n x ∈ (multilinear K A D).obj n ↔
      x ∈ ((ihom (A i)).obj D).core.obj n ∧ ∀ v : ⦋0⦌ ⟶ n.unop,
        PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ (((ihom (A i)).obj D).map v.op x)) := by
  refine and_comm.trans (and_congr ?_ ?_)
  · rw [mem_core_iff, mem_core_iff]
    refine forall_congr' fun f ↦ ?_
    have h : ((ihom (piObj A)).obj D).map f.op ((unary A i D).app n x) =
        (unary A i D).app _ (((ihom (A i)).obj D).map f.op x) :=
      (NatTrans.naturality_apply (unary A i D) f.op x).symm
    refine (Edge.isEquivalence_iff_of_edge_eq (e := .mk' _) (e' := .mk' _) h).trans
      ⟨fun h' ↦ ?_, fun h' ↦ h'.mk'_app _⟩
    refine (Edge.isEquivalence_iff_of_edge_eq (e := .mk' _) (e' := .mk' _) ?_).1
      (h'.mk'_app (inv (unary A i D)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (unary A i D)) _) _
  · refine (mem_fullEnhancedSubcategory_obj_iff _ _).trans (forall_congr' fun v ↦ ?_)
    refine Iff.trans (Iff.of_eq (congrArg (ColimitSketch.IsContinuous _) ?_))
      (isContinuous_pi_iff_of_subsingleton K _)
    refine (congrArg (ihomObj₀Equiv _ _)
      (NatTrans.naturality_apply (unary A i D) v.op x).symm).trans ?_
    rw [ihomObj₀Equiv_apply, ihomObj₀Equiv_apply]
    rfl

end SSet

end
