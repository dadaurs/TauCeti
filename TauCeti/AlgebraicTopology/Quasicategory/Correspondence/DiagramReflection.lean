/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramEquivalence

/-!
# Natural equivalences and the interval diagram

The universal interval diagram takes equivalent functors to equivalent
diagrams. We use the core as a Kan parameter and the connected components
of its twisted arrows to transport an invertible edge.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

namespace SSet.corr

open relative

variable {X K C : SSet.{u}} {E : Set (C _⦋1⦌)}

private def atPoint (x : K _⦋0⦌) : (twistedArrow.obj K) _⦋0⦌ := K.σ 0 x

private lemma project_atPoint (x : K _⦋0⦌) :
    (twistedArrowProjection.app K).app _ (atPoint x) = x := by
  change K.map (firstHalf.app ⦋0⦌).op (K.map (SimplexCategory.σ 0).op x) = _
  have h : firstHalf.app ⦋0⦌ ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ := by
    ext i : 3
    fin_cases i; rfl
  erw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp, h, op_id, K.map_id]
  rfl

private lemma iso_atPoint [KanComplex K] [Quasicategory C]
    (f : twistedArrow.obj K ⟶ C) {x y : K _⦋0⦌} (e : Edge x y) :
    Nonempty (HomotopyCategory.mk (f.app _ (atPoint x)) ≅
      HomotopyCategory.mk (f.app _ (atPoint y))) := by
  have h : π₀.mk (atPoint x) = π₀.mk (atPoint y) := by
    apply (IsWeakHomotopyEquivalence.bijective_mapπ₀ (twistedArrowProjection.app K)).injective
    rw [mapπ₀_mk, mapπ₀_mk, project_atPoint, project_atPoint]
    exact π₀.sound e
  let g := Subcomplex.lift f (ordinalSubdivision.range_le_core double f)
  obtain ⟨α⟩ := (π₀.mk_eq_mk_iff_nonempty_edge _ _).mp
    (show π₀.mk (g.app _ (atPoint x)) = π₀.mk (g.app _ (atPoint y)) by
      rw [← mapπ₀_mk, ← mapπ₀_mk, h])
  exact HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨α.map C.core.ι, (core.isEquivalence α).map _⟩

private lemma curry_twist_atPoint (f : K ⟶ (ihom X).obj (corr C E)) (x : K _⦋0⦌) :
    (curry (twist (uncurry f))).app _ (atPoint x) =
      (ihomObj₀Equiv _ _).symm (toTwistedArrow (ihomObj₀Equiv _ _ (f.app _ x))) := by
  apply (Equiv.eq_symm_apply _).mpr
  rw [ihomObj₀Equiv_app, uncurry_curry, ihomObj₀Equiv_app, twist_vertex]
  rfl

theorem nonempty_iso_toTwistedArrow_iff [Quasicategory C] (hE : IsGeometricSetup C E)
    {p q : X ⟶ corr C E} :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow p)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (toTwistedArrow q))) ↔
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm p) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm q)) := by
  refine ⟨nonempty_iso_of_toTwistedArrow hE, fun h ↦ ?_⟩
  have := quasicategory hE
  let Y := (ihom X).obj (corr C E)
  let x : (Y.core : SSet) _⦋0⦌ := ⟨(ihomObj₀Equiv _ _).symm p, mem_core_obj_zero _⟩
  let y : (Y.core : SSet) _⦋0⦌ := ⟨(ihomObj₀Equiv _ _).symm q, mem_core_obj_zero _⟩
  obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp h
  let α : Edge x y := Edge.mk ⟨e.edge, (Edge.edge_mem_core_iff e).mpr he⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have r := iso_atPoint (curry (twist (uncurry Y.core.ι))) α
  rw [curry_twist_atPoint, curry_twist_atPoint] at r
  rw [show Y.core.ι.app _ x = (ihomObj₀Equiv _ _).symm p from rfl,
    show Y.core.ι.app _ y = (ihomObj₀Equiv _ _).symm q from rfl,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at r
  exact r

end SSet.corr
