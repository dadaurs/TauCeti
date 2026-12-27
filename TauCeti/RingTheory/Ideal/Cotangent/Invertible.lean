/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Cotangent.Semilinear
public import TauCeti.RingTheory.PicardGroup.SemilinearTensor
import TauCeti.RingTheory.Ideal.Cotangent.ExtendScalars

/-!
# Base change of conormal lines

Suppose that an ideal and its extension along a ring map are both invertible.
Then the induced map of conormal modules is a base change over the quotient
rings. The same holds on every tensor power. There is no flatness hypothesis
on the ring map, nor a choice of generator.
-/

public noncomputable section

open TensorProduct PiTensorProduct

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
  [Module.Invertible A I] [Module.Invertible B J]

/-- The conormal module of an effective Cartier divisor is a line bundle. -/
instance invertible_cotangent : Module.Invertible (A ⧸ I) I.Cotangent :=
  Module.Invertible.congr I.isBaseChange_toCotangent.equiv

variable (f : A →+* B) (h : I.map f = J)

local notation "h₀" => Ideal.map_le_iff_le_comap.mp (Eq.le h)
local notation "q" => Ideal.quotientMap J f h₀

/-- Scalar extension of the conormal line along the map on quotient rings. -/
@[expose] def conormalBaseChange :
    letI := (q).toAlgebra
    (B ⧸ J) ⊗[A ⧸ I] I.Cotangent ≃ₗ[B ⧸ J] J.Cotangent :=
  Module.Invertible.semilinearBaseChange (conormalMap f h₀) (span_range_conormalMap f h₀ h)

theorem conormalBaseChange_tmul (b : B ⧸ J) (x : I.Cotangent) :
    letI := (q).toAlgebra
    conormalBaseChange f h (b ⊗ₜ[A ⧸ I] x) = b • conormalMap f h₀ x := rfl

theorem conormalBaseChange_tmul_toCotangent (b : B ⧸ J) (x : I) :
    letI := (q).toAlgebra
    conormalBaseChange f h (b ⊗ₜ[A ⧸ I] I.toCotangent x) =
      b • J.toCotangent ⟨f x, (h₀) x.property⟩ :=
  congrArg (b • ·) (conormalMap_toCotangent f h₀ x)

/-- Base change for arbitrary conormal powers. -/
@[expose] def conormalPowerBaseChange (n : ℕ) :
    letI := (q).toAlgebra
    (B ⧸ J) ⊗[A ⧸ I] (⨂[A ⧸ I]^n) I.Cotangent ≃ₗ[B ⧸ J] (⨂[B ⧸ J]^n) J.Cotangent :=
  lineBaseChange (fun _ : Fin n ↦ conormalMap f h₀) (fun _ ↦ span_range_conormalMap f h₀ h)

theorem conormalPowerBaseChange_tmul (n : ℕ) (b : B ⧸ J) (x : (⨂[A ⧸ I]^n) I.Cotangent) :
    letI := (q).toAlgebra
    conormalPowerBaseChange f h n (b ⊗ₜ[A ⧸ I] x) =
      b • PiTensorProduct.map (fun _ : Fin n ↦ conormalMap f h₀) x := rfl

theorem conormalPowerBaseChange_tmul_tprod (n : ℕ) (b : B ⧸ J) (x : Fin n → I.Cotangent) :
    letI := (q).toAlgebra
    conormalPowerBaseChange f h n (b ⊗ₜ[A ⧸ I] tprod (A ⧸ I) x) =
      b • tprod (B ⧸ J) (fun i ↦ conormalMap f h₀ (x i)) :=
  lineBaseChange_tmul_tprod _ _ b x

end Ideal
