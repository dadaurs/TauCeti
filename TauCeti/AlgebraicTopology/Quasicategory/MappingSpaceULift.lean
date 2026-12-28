/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Restriction
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ULift

/-!
# Universe lifts reflect weak homotopy equivalences

A map of simplicial sets is a weak homotopy equivalence exactly when its universe lift is one
(`SSet.isWeakHomotopyEquivalence_uliftFunctor_map_iff`). Consequently, a map of simplicial sets
induces weak homotopy equivalences of right mapping spaces exactly when its universe lift does
(`SSet.rightMappingSpace.isWeakHomotopyEquivalence_map_uliftFunctor_map_iff`).
-/

public section

open CategoryTheory MorphismProperty Simplicial HomotopicalAlgebra Opposite

universe v u

namespace SSet

open modelCategoryQuillen

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- **Universe lifts reflect weak homotopy equivalences.** -/
theorem isWeakHomotopyEquivalence_uliftFunctor_map_iff :
    IsWeakHomotopyEquivalence (uliftFunctor.{v}.map f) ↔ IsWeakHomotopyEquivalence f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isWeakHomotopyEquivalence_uliftFunctor_map f⟩
  -- Embed `Y` in a Kan complex and factor the composite as an anodyne map and a fibration.
  obtain ⟨Y', j, _, hj, hj'⟩ := exists_kanComplex_anodyneExtensions_uliftFunctor_map.{v} Y
  have := hj.isWeakHomotopyEquivalence
  have := hj'.isWeakHomotopyEquivalence
  let d := factorizationData anodyneExtensions (fibrations SSet.{u}) (f ≫ j)
  have hp : Fibration d.p := (HomotopicalAlgebra.fibration_iff _).2 d.hp
  have := d.hi.isWeakHomotopyEquivalence
  have := isWeakHomotopyEquivalence_uliftFunctor_map.{v} d.i
  have : Fibration (uliftFunctor.{v}.map d.p) := inferInstance
  have : IsWeakHomotopyEquivalence (uliftFunctor.{v}.map (f ≫ j)) := by
    rw [Functor.map_comp]
    infer_instance
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_uliftFunctor_map_iff.{v}.1
      (rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp
        (f := uliftFunctor.{v}.map (f ≫ j)) (i := uliftFunctor.{v}.map d.i) ‹_›
        (by rw [← Functor.map_comp, d.fac])))
  have : IsWeakHomotopyEquivalence (f ≫ j) := by
    rw [← d.fac]
    infer_instance
  exact .of_postcomp f j

private lemma isWeakHomotopyEquivalence_iff_of_iso {A A' B B' : SSet.{u}} {g : A ⟶ B}
    {g' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B') (h : g ≫ b.hom = a.hom ≫ g') :
    IsWeakHomotopyEquivalence g ↔ IsWeakHomotopyEquivalence g' := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsWeakHomotopyEquivalence (a.hom ≫ g') := by
      rw [← h]
      infer_instance
    exact .of_precomp a.hom g'
  · have : IsWeakHomotopyEquivalence (g ≫ b.hom) := by
      rw [h]
      infer_instance
    exact .of_postcomp g b.hom

/-- A map of simplicial sets induces a weak homotopy equivalence of right mapping spaces exactly
when its universe lift does. -/
theorem rightMappingSpace.isWeakHomotopyEquivalence_map_uliftFunctor_map_iff (x y : X _⦋0⦌) :
    IsWeakHomotopyEquivalence
        (rightMappingSpace.map (ULift.up x) (ULift.up y) (uliftFunctor.{v}.map f)) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y f) := by
  exact (isWeakHomotopyEquivalence_iff_of_iso _ _
    (rightMappingSpace.map_comp_uliftIso_hom.{u, v} x y f)).trans
      (isWeakHomotopyEquivalence_uliftFunctor_map_iff.{v} _)

end SSet
