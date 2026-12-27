/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationVanishing
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Algebra.Homology.Single.Cokernel
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Augmentation of the tensor complex for Nygaard reduction

Any projective resolution of the coefficient quotient gives a chain
comparison with the ordinary reduction. The map is the augmentation
followed by reduction, with no choice of splitting.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

universe u

namespace TauCeti.Prismatic.Nygaard

variable {B : Type u} [CommRing B] (M : Type u) [AddCommGroup M] [Module B M]
  (I : Ideal B) (P : ProjectiveResolution (ModuleCat.of B (B ⧸ I)))

local notation "X" => ModuleCat.of B M
local notation "Y" => ModuleCat.of B (B ⧸ I)
local notation "K" => P.complex.tensorCoefficients.obj X
local notation "F" => tensorLeft X

/-- Tensor the augmentation with a module in degree zero. -/
def tensorAugmentation : K ⟶ (ChainComplex.single₀ (ModuleCat.{u} B)).obj ((F).obj Y) :=
  (ChainComplex.toSingle₀Equiv K _).symm ⟨(F).map (P.π.f 0), by
    change (F).map (P.complex.d 1 0) ≫ (F).map (P.π.f 0) = 0
    rw [← Functor.map_comp, P.complex_d_comp_π_f_zero, Functor.map_zero]⟩

theorem tensorAugmentation_f_zero :
    (tensorAugmentation M I P).f 0 = (F).map (P.π.f 0) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The tensor augmentation is a quasi-isomorphism when the higher Tor vanish. -/
theorem quasiIso_tensorAugmentation
    (h : ∀ i, IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj X).obj Y)) :
    QuasiIso (tensorAugmentation M I P) := by
  constructor
  intro i
  cases i with
  | zero =>
    exact ChainComplex.quasiIsoAt₀_of_map P.complex P.π F _ (tensorAugmentation_f_zero M I P)
  | succ i =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact (P.isZero_Tor_iff X _).mp (h i)

/-- Augment to the quotient module itself. -/
def reductionAugmentation :
    K ⟶ (ChainComplex.single₀ (ModuleCat.{u} B)).obj
      (ModuleCat.of B (M ⧸ I • (⊤ : Submodule B M))) :=
  tensorAugmentation M I P ≫
    (ChainComplex.single₀ (ModuleCat.{u} B)).map
      (TensorProduct.tensorQuotEquivQuotSMul M I).toModuleIso.hom

/-- A pure tensor maps to the reduction of the indicated multiple. -/
theorem reductionAugmentation_f_zero_tmul (x : M) (y : P.complex.X 0)
    {b : B} (hy : P.π.f 0 y = Ideal.Quotient.mk I b) :
    (reductionAugmentation M I P).f 0 (x ⊗ₜ[B] y) =
      (Submodule.Quotient.mk (b • x) : M ⧸ I • (⊤ : Submodule B M)) := by
  rw [reductionAugmentation, HomologicalComplex.comp_f, tensorAugmentation_f_zero]
  change tensorQuotEquivQuotSMul M I (x ⊗ₜ[B] (P.π.f 0 y : B ⧸ I)) = _
  rw [hy, tensorQuotEquivQuotSMul_tmul_mk]

theorem quasiIso_reductionAugmentation
    (h : ∀ i, IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj X).obj Y)) :
    QuasiIso (reductionAugmentation M I P) := by
  have := quasiIso_tensorAugmentation M I P h
  unfold reductionAugmentation
  infer_instance

end TauCeti.Prismatic.Nygaard
