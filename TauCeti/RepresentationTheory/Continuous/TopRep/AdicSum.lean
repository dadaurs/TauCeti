/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DirectSumMap
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
public import Mathlib.RepresentationTheory.Continuous.TopRep

/-!
# Adically completed direct sums of topological representations

Give the completion of the algebraic direct sum the adic module topology and the
diagonal action. The projections onto complete summands are continuous equivariant
maps. This construction uses the adic topology even for an infinite index set.
-/

public noncomputable section

namespace TopRep

open DirectSum CategoryTheory

universe u v w

variable {R : Type u} [CommRing R] [t : TopologicalSpace R] {G : Type*} [Group G]
  {J : Type v} (I : Ideal R) (hR : t = I.adicTopology)
  (Y : J → TopRep.{max v w} R G)

/-- Scalars act continuously on modules equipped with the adic module topology. -/
theorem adic_smul (hR : t = I.adicTopology) (V : Type*) [AddCommGroup V] [Module R V] :
    @ContinuousSMul R V _ t (I.adicModuleTopology V) := by
  rw [hR]
  infer_instance

/-- The completed direct sum with the diagonal group action. -/
@[expose] def adicSum (hR : t = I.adicTopology) (Y : J → TopRep.{max v w} R G) :
    TopRep.{max v w} R G := by
  let V := AdicCompletion I (⨁ j, (Y j).V)
  letI := I.adicModuleTopology V
  haveI : IsTopologicalAddGroup V := by infer_instance
  haveI : ContinuousSMul R V := adic_smul I hR V
  let f (g : G) (j : J) := ((Y j).ρ g).toLinearMap
  exact TopRep.of (X := V) ⟨{
    toFun := fun g ↦ ⟨adicLmap I (f g), LinearMap.continuous_adicModuleTopology _ I⟩
    map_one' := by
      have h1 : f 1 = fun j ↦ LinearMap.id (R := R) (M := (Y j).V) := by
        funext j
        simp only [f, map_one]
        rfl
      rw [h1, adicLmap_id]
      rfl
    map_mul' := fun g h ↦ by
      have hgh : f (g * h) = fun j ↦ (f g j).comp (f h j) := by
        funext j
        simp only [f, map_mul]
        rfl
      rw [hgh, adicLmap_comp]
      rfl }⟩

variable [∀ j, IsAdicComplete I (Y j).V]

/-- Evaluation of the diagonal action in a complete coordinate. -/
theorem adicCoord_action (g : G) (x : (adicSum I hR Y).V) (j : J) :
    adicCoord I (fun j ↦ (Y j).V) j ((adicSum I hR Y).ρ g x) =
      (Y j).ρ g (adicCoord I (fun j ↦ (Y j).V) j x) :=
  adicCoord_adicLmap I (fun j ↦ ((Y j).ρ g).toLinearMap) x j

/-- The continuous equivariant projection onto an adically topologized summand. -/
def adicSumπ (hR : t = I.adicTopology) (j : J)
    (hj : (Y j).hV3 = I.adicModuleTopology (Y j).V) : adicSum I hR Y ⟶ Y j :=
  ConcreteCategory.ofHom (C := TopRep R G) {
    toLinearMap := adicCoord I (fun j ↦ (Y j).V) j
    cont := by
      rw [hj]
      exact LinearMap.continuous_adicModuleTopology _ I
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ adicCoord_action I hR Y g x j }

/-- The projection has the expected formula on the underlying module. -/
theorem adicSumπ_apply (j : J) (hj : (Y j).hV3 = I.adicModuleTopology (Y j).V)
    (x : (adicSum I hR Y).V) :
    (adicSumπ I Y hR j hj).hom x = adicCoord I (fun j ↦ (Y j).V) j x := (rfl)

end TopRep
