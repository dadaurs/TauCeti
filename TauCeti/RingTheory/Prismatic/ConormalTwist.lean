/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.AlongTensor
public import TauCeti.RingTheory.Prismatic.ConormalMap

/-!
# Base change and cancellation for Hodge–Tate twists

For a map of prisms, extension of scalars of a module over the residue
ring commutes with tensoring by a conormal power. A semilinear map becomes
an isomorphism after scalar extension if and only if its twist does. This
is a statement about modules and does not require a cohomological comparison.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B} (f : Hom P Q) (n : ℕ)

local notation "L" => (⨂[A ⧸ Prism.ideal P]^n) (Ideal.Cotangent (Prism.ideal P))
local notation "L'" => (⨂[B ⧸ Prism.ideal Q]^n) (Ideal.Cotangent (Prism.ideal Q))

theorem lift_conormalPower_bijective :
    Function.Bijective (TensorAlong.lift (f.conormalPower n)) := by
  apply (TensorAlong.lift_bijective_iff_of_invertible _).mpr
  exact (PiTensorProduct.span_range_map_eq_top_iff (fun _ : Fin n ↦ f.conormal)).mpr
    (fun _ ↦ Ideal.span_range_conormalMap f.toRingHom
      (Ideal.map_le_iff_le_comap.mp f.map_ideal_le) f.map_ideal_eq)

variable (M : Type*) [AddCommGroup M] [Module (A ⧸ P.ideal) M]

/-- Extend scalars on the coefficient module and transport the conormal twist. -/
@[expose] def twistBaseChange :
    TensorAlong f.residue (M ⊗[A ⧸ P.ideal] (L)) ≃ₗ[B ⧸ Q.ideal]
      TensorAlong f.residue M ⊗[B ⧸ Q.ideal] (L') :=
  (TensorAlong.tensorEquiv f.residue M (L)).trans (TensorProduct.congr (LinearEquiv.refl _ _)
    (LinearEquiv.ofBijective _ (f.lift_conormalPower_bijective n)))

variable {M}

theorem twistBaseChange_tmul (b : B ⧸ Q.ideal) (x : M) (y : L) :
    f.twistBaseChange n M (TensorAlong.tmul b (x ⊗ₜ[A ⧸ P.ideal] y)) =
      TensorAlong.tmul b x ⊗ₜ[B ⧸ Q.ideal] f.conormalPower n y := by
  rw [twistBaseChange, LinearEquiv.trans_apply, TensorAlong.tensorEquiv_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.ofBijective_apply,
    TensorAlong.lift_tmul, one_smul]

variable {N : Type*} [AddCommGroup N] [Module (B ⧸ Q.ideal) N] (g : M →ₛₗ[f.residue] N)

/-- Linearization of the twisted semilinear map in the base change coordinates. -/
theorem lift_twisted :
    TensorAlong.lift (TensorProduct.map g (f.conormalPower n)) =
      ((TensorAlong.lift g).rTensor (L')).comp (f.twistBaseChange n M).toLinearMap := by
  apply TensorAlong.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorAlong.lift_tmul, one_smul, TensorProduct.map_tmul,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twistBaseChange_tmul,
      LinearMap.rTensor_tmul, TensorAlong.lift_tmul, one_smul]
  | add x y hx hy => rw [TensorAlong.tmul_add, map_add, map_add, hx, hy]

/-- Conormal twists do not affect the base change criterion. -/
theorem lift_twisted_bijective_iff :
    Function.Bijective (TensorAlong.lift (TensorProduct.map g (f.conormalPower n))) ↔
      Function.Bijective (TensorAlong.lift g) :=
  TensorAlong.lift_tensorMap_bijective_iff g _ (f.lift_conormalPower_bijective n)

end TauCeti.Prism.Hom
