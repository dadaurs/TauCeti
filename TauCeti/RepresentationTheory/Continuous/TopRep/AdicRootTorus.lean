/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicRootWeight
public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicOrbit

/-!
# Continuous action on the completed tower of q-tori

The action is jointly continuous for every finitely generated defining
ideal containing p and q minus one. Check orbit continuity on Laurent
monomials before passing to the completion.
-/

public noncomputable section

namespace PadicInt.AdicRoots

open Multiplicative AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (u : AdicRoots p I)
  (ht : t = I.adicTopology) (hI : I.FG) [T2Space R] {ι : Type*} [Fintype ι]

local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "Λ" => AddMonoidAlgebra R (ι → Localization.Away (p : ℤ))
local notation "Ω" => I.extendedIdealCompletion Λ

/-- Evaluation of a fractional weight at a lattice element. -/
def evaluation (g : Γ) : Multiplicative (ι → Localization.Away (p : ℤ)) →* R where
  toFun m := u.weight ht hI m.toAdd g
  map_one' := u.weight_zero ht hI g
  map_mul' x y := u.weight_add ht hI x.toAdd y.toAdd g

/-- Dilation action on the fractional Laurent algebra. -/
def rootAction : Γ →* (Λ →ₐ[R] Λ) where
  toFun g := charTwistAlgHom (u.evaluation ht hI g)
  map_one' := by
    have h : u.evaluation (ι := ι) ht hI 1 = 1 :=
      MonoidHom.ext fun x ↦ map_one (u.weight ht hI x.toAdd)
    rw [h]
    exact charTwistAlgHom_one
  map_mul' g h := by
    have e : u.evaluation ht hI (g * h) =
        u.evaluation ht hI g * u.evaluation ht hI h :=
      MonoidHom.ext fun x ↦ map_mul (u.weight ht hI x.toAdd) g h
    rw [e]
    exact (charTwistAlgHom_comp _ _).symm

theorem rootAction_single (g : Γ) (m : ι → Localization.Away (p : ℤ)) (r : R) :
    u.rootAction ht hI g (single m r) = single m (u.weight ht hI m g * r) :=
  charTwistAlgHom_single (u.evaluation ht hI g) m r

/-- Extend the q-action along the completion of the Laurent algebra. -/
def completedAction : Γ →* (Ω →ₐ[R] Ω) where
  toFun g := I.extendedIdealCompletionMap (A := Λ) (B := Λ) (u.rootAction ht hI g)
  map_one' := by
    rw [map_one]
    exact I.extendedIdealCompletionMap_id (A := Λ)
  map_mul' g h := by
    rw [map_mul]
    exact I.extendedIdealCompletionMap_comp (u.rootAction ht hI g)
      (u.rootAction ht hI h)

theorem completedAction_of (g : Γ) (x : Λ) :
    u.completedAction ht hI g (I.extendedIdealToCompletionₐ Λ x) =
      I.extendedIdealToCompletionₐ Λ (u.rootAction ht hI g x) := by
  change I.extendedIdealCompletionMap (u.rootAction ht hI g) _ = _
  rw [Ideal.extendedIdealToCompletionₐ, TauCeti.AlgFiltration.toCompletionₐ_apply,
    TauCeti.AlgFiltration.toCompletionₐ_apply, Ideal.extendedIdealCompletionMap_toCompletion]

theorem completedCoeff_rootAction (g : Γ) (x : Ω) (m : ι → Localization.Away (p : ℤ)) :
    completedCoeff I m (u.completedAction ht hI g x) =
      u.weight ht hI m g * completedCoeff I m x :=
  completedCoeff_twist I (u.evaluation ht hI g) x m

end PadicInt.AdicRoots

namespace TopRep

open PadicInt PadicInt.AdicRoots AddMonoidAlgebra Multiplicative

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (u : AdicRoots p I)
  (ht : t = I.adicTopology) (hI : I.FG) [T2Space R] (ι : Type*) [Fintype ι]

local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "Λ" => AddMonoidAlgebra R (ι → Localization.Away (p : ℤ))
local notation "Ω" => I.extendedIdealCompletion Λ

/-- The representation of the p-adic lattice by coordinate dilations. -/
abbrev adicRootTorus :=
  adicAlgebraAction I ht (u.completedAction (ι := ι) ht hI)

theorem adicRootTorus_action (g : Γ) (x : Ω) :
    (adicRootTorus u ht hI ι).ρ g x = u.completedAction ht hI g x := (rfl)

theorem continuous_adicRootTorus :
    Continuous fun x : Γ × (adicRootTorus u ht hI ι).V ↦ (adicRootTorus u ht hI ι).ρ x.1 x.2 := by
  let _ := I.adicModuleTopology Ω
  have : IsTopologicalAddGroup Ω := by infer_instance
  have : ContinuousSMul R Ω := adic_smul I ht Ω
  refine continuous_completedAdicAction I ht (u.completedAction ht hI) hI fun a ↦ ?_
  simp_rw [completedAction_of]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | single m r =>
    have h (g : Γ) : I.extendedIdealToCompletionₐ Λ (u.rootAction ht hI g (single m r)) =
        u.weight ht hI m g • I.extendedIdealToCompletionₐ Λ (single m r) := by
      rw [rootAction_single, ← map_smul, smul_single, smul_eq_mul]
    simp_rw [h]
    exact (u.weight ht hI m).continuous.smul continuous_const

end TopRep
