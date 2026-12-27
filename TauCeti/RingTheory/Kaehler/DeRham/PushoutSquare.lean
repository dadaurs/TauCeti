/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.MapSquareDegree
public import TauCeti.LinearAlgebra.ExteriorPower.Localization
public import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Pullback of forms along a pushout square

The canonical pullback on relative forms exhibits the target as the
scalar extension of the source in each degree. This identifies the
semilinear pullback with the exterior power of the base change
isomorphism for Kähler differentials.
-/

public noncomputable section

open scoped TensorProduct KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra A B] [Algebra S B] [Algebra R B]
  [IsScalarTower R S B] [IsScalarTower R A B] (n : ℕ)

theorem algebraMap_square (x : R) :
    algebraMap A B (algebraMap R A x) = algebraMap S B (algebraMap R S x) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

local notation "c" => algebraMap_square R S A B
local notation "F" => mapDegree (algebraMap R S) (algebraMap A B) (c) n

/-- Pullback along the two algebra maps across a commutative square. -/
@[expose] def pullbackDegree : (⋀[A]^n Ω[A⁄R]) →ₗ[A] (⋀[B]^n Ω[B⁄S]) where
  toFun := F
  map_add' := map_add _
  map_smul' a x := by rw [map_smulₛₗ, IsScalarTower.algebraMap_smul, RingHom.id_apply]

theorem pullbackDegree_ιMulti (v : Fin n → Ω[A⁄R]) :
    pullbackDegree R S A B n (exteriorPower.ιMulti A n v) =
      exteriorPower.ιMulti B n (fun i ↦ KaehlerDifferential.map R S A B (v i)) := by
  have he (x : Ω[A⁄R]) :
      KaehlerDifferential.mapSquare (algebraMap R S) (algebraMap A B) (c) x =
        KaehlerDifferential.map R S A B x := by
    induction x using KaehlerDifferential.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul a x hx => rw [map_smulₛₗ, _root_.map_smul, hx, IsScalarTower.algebraMap_smul]
    | D x => rw [KaehlerDifferential.mapSquare_D, KaehlerDifferential.map_D]
  change (F) _ = _
  rw [mapDegree, exteriorPower.semilinearMap_ιMulti]
  simp only [Function.comp_def, he]

variable [Algebra.IsPushout R S A B]

local notation "H" => KaehlerDifferential.isBaseChange_map R S A B

theorem pullbackDegree_eq :
    pullbackDegree R S A B n =
      ((H).exteriorPowerEquiv n).toLinearMap.restrictScalars A ∘ₗ
        TensorProduct.mk A B (⋀[A]^n Ω[A⁄R]) 1 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change pullbackDegree R S A B n (exteriorPower.ιMulti A n v) =
    (H).exteriorPowerEquiv n (1 ⊗ₜ[A] exteriorPower.ιMulti A n v)
  rw [pullbackDegree_ιMulti, IsBaseChange.exteriorPowerEquiv_tmul_ιMulti, one_smul]

/-- Base change of the algebra over the coefficient ring commutes with relative forms. -/
theorem isBaseChange_pullbackDegree : IsBaseChange B (pullbackDegree R S A B n) := by
  rw [pullbackDegree_eq]
  exact (H).exteriorPower n

theorem exteriorPowerEquiv_tmul (b : B) (x : ⋀[A]^n Ω[A⁄R]) :
    (H).exteriorPowerEquiv n (b ⊗ₜ[A] x) = b • (F) x := by
  change _ = b • pullbackDegree R S A B n x
  rw [pullbackDegree_eq]
  change _ = b • (H).exteriorPowerEquiv n (1 ⊗ₜ[A] x)
  rw [← _root_.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end TauCeti.KaehlerDeRham
