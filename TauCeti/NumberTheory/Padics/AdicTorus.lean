/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicPower
public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra

/-!
# The p-adic q-action on a completed split torus

Pair a p-adic lattice vector with the integral exponent vector of a
monomial, then exponentiate q. On each coordinate generator this gives
the usual dilation by q, including for negative Laurent exponents.
-/

public noncomputable section

namespace PadicInt

open Multiplicative AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I) {ι : Type*} [Fintype ι]

local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "Λ" => AddMonoidAlgebra R (ι → ℤ)
local notation "Ω" => I.extendedIdealCompletion Λ

/-- The character of a Laurent monomial. -/
def adicWeight (m : ι → ℤ) : Γ →ₜ* R where
  toFun g := adicPower hp hq (∑ i, (m i : ℤ_[p]) * g.toAdd i)
  map_one' := by simpa using adicPower_natCast hp hq 0
  map_mul' g h := by simp [mul_add, Finset.sum_add_distrib, adicPower_add]
  continuous_toFun := (continuous_adicPower hp hq ht).comp
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_toAdd))

theorem adicWeight_apply (m : ι → ℤ) (g : Γ) :
    adicWeight ht hp hq m g = adicPower hp hq (∑ i, (m i : ℤ_[p]) * g.toAdd i) := (rfl)

theorem adicWeight_single [DecidableEq ι] (m : ι → ℤ) (i : ι) :
    adicWeight ht hp hq m (ofAdd (Pi.single i 1)) = (↑(q ^ m i) : R) := by
  change adicPower hp hq (∑ j, (m j : ℤ_[p]) * (Pi.single i 1 : ι → ℤ_[p]) j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
    exact adicPower_intCast hp hq q rfl (m i)
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- Evaluate the weight pairing at a fixed p-adic lattice element. -/
def adicEvaluation (g : Γ) : Multiplicative (ι → ℤ) →* R where
  toFun m := adicWeight ht hp hq m.toAdd g
  map_one' := by
    change adicPower hp hq (∑ i, (((0 : ι → ℤ) i : ℤ_[p])) * g.toAdd i) = 1
    simpa using adicPower_natCast hp hq 0
  map_mul' x y := by
    simp [adicWeight, add_mul, Finset.sum_add_distrib, adicPower_add]
    rfl

/-- Dilation action on the integral Laurent algebra. -/
def adicTorusAction : Γ →* (Λ →ₐ[R] Λ) where
  toFun g := charTwistAlgHom (adicEvaluation ht hp hq g)
  map_one' := by
    have h : adicEvaluation (ι := ι) ht hp hq 1 = 1 :=
      MonoidHom.ext fun x ↦ map_one (adicWeight ht hp hq x.toAdd)
    rw [h]
    exact charTwistAlgHom_one
  map_mul' g h := by
    have e : adicEvaluation ht hp hq (g * h) =
        adicEvaluation ht hp hq g * adicEvaluation ht hp hq h :=
      MonoidHom.ext fun x ↦ map_mul (adicWeight ht hp hq x.toAdd) g h
    rw [e]
    exact (charTwistAlgHom_comp _ _).symm

theorem adicTorusAction_single (g : Γ) (m : ι → ℤ) (r : R) :
    adicTorusAction ht hp hq g (single m r) = single m (adicWeight ht hp hq m g * r) :=
  charTwistAlgHom_single (adicEvaluation ht hp hq g) m r

/-- Extend the q-action along the completion of the Laurent algebra. -/
def completedAdicTorusAction : Γ →* (Ω →ₐ[R] Ω) where
  toFun g := I.extendedIdealCompletionMap (A := Λ) (B := Λ) (adicTorusAction ht hp hq g)
  map_one' := by
    rw [map_one]
    exact I.extendedIdealCompletionMap_id (A := Λ)
  map_mul' g h := by
    rw [map_mul]
    exact I.extendedIdealCompletionMap_comp (adicTorusAction ht hp hq g)
      (adicTorusAction ht hp hq h)

theorem completedAdicTorusAction_of (g : Γ) (x : Λ) :
    completedAdicTorusAction ht hp hq g (I.extendedIdealToCompletionₐ Λ x) =
      I.extendedIdealToCompletionₐ Λ (adicTorusAction ht hp hq g x) := by
  change I.extendedIdealCompletionMap (adicTorusAction ht hp hq g) _ = _
  rw [Ideal.extendedIdealToCompletionₐ, TauCeti.AlgFiltration.toCompletionₐ_apply,
    TauCeti.AlgFiltration.toCompletionₐ_apply, Ideal.extendedIdealCompletionMap_toCompletion]

theorem completedCoeff_adicTorusAction (g : Γ) (x : Ω) (m : ι → ℤ) :
    completedCoeff I m (completedAdicTorusAction ht hp hq g x) =
      adicWeight ht hp hq m g * completedCoeff I m x :=
  completedCoeff_twist I (adicEvaluation ht hp hq g) x m

theorem completedCoeff_adicTorusAction_single [DecidableEq ι] (i : ι) (x : Ω) (m : ι → ℤ) :
    completedCoeff I m (completedAdicTorusAction ht hp hq (ofAdd (Pi.single i 1)) x) =
      (↑(q ^ m i) : R) * completedCoeff I m x := by
  rw [completedCoeff_adicTorusAction, adicWeight_single]

end PadicInt
