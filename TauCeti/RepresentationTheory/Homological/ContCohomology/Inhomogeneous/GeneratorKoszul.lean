/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic
public import TauCeti.Algebra.Homology.ModuleCat.TwoTermComparison
public import TauCeti.RingTheory.KoszulComplex.OneOperator
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Evaluation from continuous cochains to the one-operator Koszul complex

For any group element, evaluate degree zero at the empty tuple and degree
one at that element. The inhomogeneous differential becomes the operator
given by the action of the element minus the identity.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex ComplexShape TauCeti

variable {k : Type*} [CommRing k] [TopologicalSpace k] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep k G}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (s : G)

local notation "K" => continuousInhomogeneousCochains X hX
local notation "L" => extend (K) embeddingUpNat
local notation "E[" q "]" => extendXIso (K) embeddingUpNat (i := q) (i' := (q : ℤ)) rfl

/-- The endomorphism associated to the generator. -/
abbrev generatorOperator (X : TopRep k G) (s : G) : Module.End k X.V :=
  (X.ρ s).toLinearMap - LinearMap.id

local notation "D" => generatorOperator X s
local notation "B" => oneOperatorKoszul D

/-- Read an extended inhomogeneous cochain at a tuple. -/
def extendedCochainEval {n : ℕ} (g : Fin n → G) : (L).X (n : ℤ) →ₗ[k] X.V where
  toFun x := E[n].hom x g
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl

theorem extendedCochainEval_apply {n : ℕ} (g : Fin n → G) (x : (L).X (n : ℤ)) :
    extendedCochainEval hX g x = E[n].hom x g := (rfl)

theorem extendedCochainEval_zero_bijective :
    Function.Bijective (extendedCochainEval hX (Fin.elim0 : Fin 0 → G)) := by
  constructor
  · intro x y h
    apply (ModuleCat.mono_iff_injective E[0].hom).mp inferInstance
    apply ContinuousMap.ext
    intro t
    rw [Subsingleton.elim t Fin.elim0]
    exact h
  · intro v
    refine ⟨E[0].inv (ContinuousMap.const _ v), ?_⟩
    rw [extendedCochainEval_apply, Iso.inv_hom_id_apply]
    rfl

theorem extendedCochainEval_d_zero (x : (L).X 0) :
    extendedCochainEval hX (fun _ : Fin 1 ↦ s) ((L).d 0 1 x) =
      D (extendedCochainEval hX Fin.elim0 x) := by
  rw [extendedCochainEval_apply, extendedCochainEval_apply,
    extend_d_eq _ _ (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [Iso.inv_hom_id_apply, continuousInhomogeneousCochains_d_zero_apply]
  rfl

/-- Evaluation at a single element as a map to its Koszul complex. -/
def generatorKoszulMap : (L) ⟶ (B) := by
  refine homToTwoTerm
    (ModuleCat.ofHom ((oneOperatorZero D).symm.toLinearMap.comp
      (extendedCochainEval hX Fin.elim0)))
    (ModuleCat.ofHom ((oneOperatorOne D).symm.toLinearMap.comp
      (extendedCochainEval hX (fun _ : Fin 1 ↦ s)))) ?_ ?_ ?_
  · exact ((K).isZero_extend_X embeddingUpNat (-1) fun i ↦ by simp).eq_of_src _ _
  · have := oneOperatorKoszul_subsingleton D 2 (by decide) (by decide)
    ext x
    exact Subsingleton.elim _ _
  · ext x : 2
    apply (oneOperatorOne D).injective
    change oneOperatorOne D ((B).d 0 1 ((oneOperatorZero D).symm
      (extendedCochainEval hX Fin.elim0 x))) = oneOperatorOne D ((oneOperatorOne D).symm
        (extendedCochainEval hX (fun _ : Fin 1 ↦ s) ((L).d 0 1 x)))
    rw [oneOperatorOne_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      extendedCochainEval_d_zero]

theorem generatorKoszulMap_zero (x : (L).X 0) :
    oneOperatorZero D ((generatorKoszulMap hX s).f 0 x) =
      extendedCochainEval hX Fin.elim0 x := by
  erw [generatorKoszulMap, homToTwoTerm_zero]
  exact LinearEquiv.apply_symm_apply _ _

theorem generatorKoszulMap_one (x : (L).X 1) :
    oneOperatorOne D ((generatorKoszulMap hX s).f 1 x) =
      extendedCochainEval hX (fun _ : Fin 1 ↦ s) x := by
  erw [generatorKoszulMap, homToTwoTerm_one]
  exact LinearEquiv.apply_symm_apply _ _

end TopRep
