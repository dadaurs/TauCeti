/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Increasing pair coordinates on the exterior square

Order the two elements of a subset to read off the exterior square in pair
coordinates. Pure wedges become the corresponding two-by-two minors.
-/

public noncomputable section

namespace exteriorPower

variable (A ι : Type*) [CommRing A] [LinearOrder ι]

local notation "Pairs" => {ij : ι × ι // Prod.fst ij < Prod.snd ij}

/-- The increasing embedding with prescribed first and second entries. -/
def pairOrderEmb (ij : Pairs) : Fin 2 ↪o ι :=
  OrderEmbedding.ofStrictMono ![ij.val.1, ij.val.2] (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact ij.property | exact absurd h (by decide))

/-- Increasing pairs correspond to two-element subsets. -/
def pairEquiv : Pairs ≃ Set.powersetCard ι 2 :=
  (show Pairs ≃ (Fin 2 ↪o ι) from
    { toFun := pairOrderEmb ι
      invFun := fun e ↦ ⟨(e 0, e 1), e.strictMono (by decide : (0 : Fin 2) < 1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun e ↦ by ext i; fin_cases i <;> rfl }).trans
    Set.powersetCard.ofFinEmbEquiv

variable [Finite ι]

/-- Exterior square of a finite free module in increasing pair coordinates. -/
def pairCoordinates : (⋀[A]^2 (ι → A)) ≃ₗ[A] (Pairs → A) :=
  ((Pi.basisFun A ι).exteriorPower 2).equivFun.trans
    (LinearEquiv.funCongrLeft A A (pairEquiv ι))

theorem pairCoordinates_ιMulti (x y : ι → A) (ij : Pairs) :
    pairCoordinates A ι (ιMulti A 2 ![x, y]) ij =
      x ij.val.1 * y ij.val.2 - x ij.val.2 * y ij.val.1 := by
  change ((Pi.basisFun A ι).exteriorPower 2).equivFun
    (ιMulti A 2 ![x, y]) (Set.powersetCard.ofFinEmbEquiv (pairOrderEmb ι ij)) = _
  rw [Module.Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Module.Basis.coord_apply, Pi.basisFun_repr, Equiv.symm_apply_apply]
  rfl

end exteriorPower
