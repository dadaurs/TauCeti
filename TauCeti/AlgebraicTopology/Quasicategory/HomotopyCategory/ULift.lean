/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
public import Mathlib.CategoryTheory.Retract

/-!
# Equivalences and retracts in a universe lift

The vertices, edges and `2`-simplices of the universe lift of a quasicategory `C` are those of `C`.
Hence two vertices are isomorphic in the homotopy category of `C`, or one is a retract of the other,
exactly when this holds in the universe lift (`SSet.nonempty_iso_mk_uliftFunctorObjEquiv_iff`,
`SSet.nonempty_retract_mk_uliftFunctorObjEquiv_iff`).
-/

public section

open CategoryTheory Simplicial

universe v u

namespace SSet

variable {C : SSet.{u}} {x y z : C _⦋0⦌}

/-- The edges of the universe lift are the edges of the original simplicial set. -/
def Edge.uliftEquiv : C.Edge x y ≃
    (uliftFunctor.{v}.obj C).Edge (C.uliftFunctorObjEquiv _ x) (C.uliftFunctorObjEquiv _ y) where
  toFun e := mk (C.uliftFunctorObjEquiv _ e.edge)
    ((uliftFunctor_obj_map_uliftFunctorObjEquiv ..).trans (congrArg _ e.src_eq))
    ((uliftFunctor_obj_map_uliftFunctorObjEquiv ..).trans (congrArg _ e.tgt_eq))
  invFun e := mk ((C.uliftFunctorObjEquiv _).symm e.edge)
    ((uliftFunctorObjEquiv_symm_map ..).symm.trans
      ((congrArg _ e.src_eq).trans (Equiv.symm_apply_apply _ _)))
    ((uliftFunctorObjEquiv_symm_map ..).symm.trans
      ((congrArg _ e.tgt_eq).trans (Equiv.symm_apply_apply _ _)))
  left_inv _ := Edge.ext ((mk_edge _ _ _).trans
    ((congrArg _ (mk_edge _ _ _)).trans (Equiv.symm_apply_apply _ _)))
  right_inv _ := Edge.ext ((mk_edge _ _ _).trans
    ((congrArg _ (mk_edge _ _ _)).trans (Equiv.apply_symm_apply _ _)))

@[simp]
lemma Edge.uliftEquiv_edge (e : C.Edge x y) :
    (uliftEquiv.{v} e).edge = C.uliftFunctorObjEquiv _ e.edge :=
  (rfl)

lemma Edge.uliftEquiv_id : uliftEquiv.{v} (.id x) = .id (C.uliftFunctorObjEquiv _ x) :=
  Edge.ext ((uliftEquiv_edge _).trans
    (uliftFunctor_obj_map_uliftFunctorObjEquiv C (SimplexCategory.σ 0).op x).symm)

/-- A triangle commutes in the universe lift exactly when it commutes. -/
lemma Edge.nonempty_compStruct_uliftEquiv_iff {e : C.Edge x y} {f : C.Edge y z} {g : C.Edge x z} :
    Nonempty (CompStruct (uliftEquiv.{v} e) (uliftEquiv f) (uliftEquiv g)) ↔
      Nonempty (CompStruct e f g) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨.mk ((C.uliftFunctorObjEquiv _).symm s.simplex)
      ((uliftFunctorObjEquiv_symm_map ..).symm.trans
        ((congrArg _ s.d₂).trans (Equiv.symm_apply_apply _ _)))
      ((uliftFunctorObjEquiv_symm_map ..).symm.trans
        ((congrArg _ s.d₀).trans (Equiv.symm_apply_apply _ _)))
      ((uliftFunctorObjEquiv_symm_map ..).symm.trans
        ((congrArg _ s.d₁).trans (Equiv.symm_apply_apply _ _)))⟩
  · rintro ⟨s⟩
    exact ⟨.mk (C.uliftFunctorObjEquiv _ s.simplex)
      ((uliftFunctor_obj_map_uliftFunctorObjEquiv ..).trans (congrArg _ s.d₂))
      ((uliftFunctor_obj_map_uliftFunctorObjEquiv ..).trans (congrArg _ s.d₀))
      ((uliftFunctor_obj_map_uliftFunctorObjEquiv ..).trans (congrArg _ s.d₁))⟩

namespace HomotopyCategory

variable [Quasicategory C]

lemma homMk_uliftEquiv_comp_eq_iff {e : C.Edge x y} {f : C.Edge y z} {g : C.Edge x z} :
    homMk (Edge.uliftEquiv.{v} e) ≫ homMk (Edge.uliftEquiv f) = homMk (Edge.uliftEquiv g) ↔
      homMk e ≫ homMk f = homMk g := by
  rw [homMk_comp_homMk_eq_iff, homMk_comp_homMk_eq_iff, Edge.nonempty_compStruct_uliftEquiv_iff]

/-- Vertices are isomorphic in the homotopy category of the universe lift exactly when they are
isomorphic in the homotopy category. -/
theorem nonempty_iso_mk_uliftFunctorObjEquiv_iff :
    Nonempty (mk (C.uliftFunctorObjEquiv.{v} _ x) ≅ mk (C.uliftFunctorObjEquiv.{v} _ y)) ↔
      Nonempty (mk x ≅ mk y) := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := homMk_surjective i.hom
    obtain ⟨f, hf⟩ := homMk_surjective i.inv
    obtain ⟨e, rfl⟩ := Edge.uliftEquiv.surjective e
    obtain ⟨f, rfl⟩ := Edge.uliftEquiv.surjective f
    refine ⟨homMk e, homMk f, ?_, ?_⟩
    · rw [← homMk_id, ← homMk_uliftEquiv_comp_eq_iff, Edge.uliftEquiv_id, homMk_id, he, hf,
        i.hom_inv_id]
    · rw [← homMk_id, ← homMk_uliftEquiv_comp_eq_iff, Edge.uliftEquiv_id, homMk_id, he, hf,
        i.inv_hom_id]
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := homMk_surjective i.hom
    obtain ⟨f, hf⟩ := homMk_surjective i.inv
    refine ⟨homMk (Edge.uliftEquiv e), homMk (Edge.uliftEquiv f), ?_, ?_⟩
    · rw [← homMk_id, ← Edge.uliftEquiv_id, homMk_uliftEquiv_comp_eq_iff, homMk_id, he, hf,
        i.hom_inv_id]
    · rw [← homMk_id, ← Edge.uliftEquiv_id, homMk_uliftEquiv_comp_eq_iff, homMk_id, he, hf,
        i.inv_hom_id]

/-- A vertex is a retract of another one in the homotopy category of the universe lift exactly when
it is one in the homotopy category. -/
theorem nonempty_retract_mk_uliftFunctorObjEquiv_iff :
    Nonempty (Retract (mk (C.uliftFunctorObjEquiv.{v} _ x)) (mk (C.uliftFunctorObjEquiv.{v} _ y))) ↔
      Nonempty (Retract (mk x) (mk y)) := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := homMk_surjective i.i
    obtain ⟨f, hf⟩ := homMk_surjective i.r
    obtain ⟨e, rfl⟩ := Edge.uliftEquiv.surjective e
    obtain ⟨f, rfl⟩ := Edge.uliftEquiv.surjective f
    refine ⟨homMk e, homMk f, ?_⟩
    rw [← homMk_id, ← homMk_uliftEquiv_comp_eq_iff, Edge.uliftEquiv_id, homMk_id, he, hf, i.retract]
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := homMk_surjective i.i
    obtain ⟨f, hf⟩ := homMk_surjective i.r
    refine ⟨homMk (Edge.uliftEquiv e), homMk (Edge.uliftEquiv f), ?_⟩
    rw [← homMk_id, ← Edge.uliftEquiv_id, homMk_uliftEquiv_comp_eq_iff, homMk_id, he, hf, i.retract]

end HomotopyCategory

end SSet
