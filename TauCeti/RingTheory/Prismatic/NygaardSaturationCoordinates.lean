/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationQInteger
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinates for reductions of finite free Nygaard grades

The scalar ring of a free grade need not be the ambient ring. A basis
over an algebra gives coordinates in its prime power quotient for both
reduced grades of the image filtration.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard

variable {B S M ι : Type*} [CommRing B] [CommRing S] [Algebra B S]
  [AddCommGroup M] [Module B M] [Module S M] [IsScalarTower B S M]
  [Finite ι] (b : Module.Basis ι S M) (a : B)

local notation "L" => span {algebraMap B S a}
local notation "U" => span {(a : B)} • (⊤ : Submodule B M)

/-- Reduce each of the basis coordinates modulo the image of `a`. -/
def residueCoordinates : M →ₗ[B] (ι → S ⧸ L) where
  toFun x i := Ideal.Quotient.mk L (b.equivFun x i)
  map_add' x y := by ext i; simp
  map_smul' r x := by
    ext i
    rw [← IsScalarTower.algebraMap_smul S r x, map_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, RingHom.id_apply, Pi.smul_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply B S (S ⧸ L), Ideal.Quotient.algebraMap_eq]

theorem residueCoordinates_surjective : Function.Surjective (residueCoordinates b a) := by
  intro f
  choose x hx using fun i ↦ (Ideal.Quotient.mk_surjective (f i))
  refine ⟨b.equivFun.symm x, funext fun i ↦ ?_⟩
  change Ideal.Quotient.mk L (b.equivFun (b.equivFun.symm x) i) = _
  rw [LinearEquiv.apply_symm_apply, hx]

theorem ker_residueCoordinates : LinearMap.ker (residueCoordinates b a) = U := by
  ext x
  rw [LinearMap.mem_ker, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    have hd : ∀ i, algebraMap B S a ∣ b.equivFun x i :=
      fun i ↦ Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i))
    choose y hy using hd
    refine ⟨b.equivFun.symm y, Submodule.mem_top, b.equivFun.injective ?_⟩
    rw [← IsScalarTower.algebraMap_smul S a, map_smul, LinearEquiv.apply_symm_apply]
    exact funext fun i ↦ (hy i).symm
  · rintro ⟨y, _, rfl⟩
    ext i
    change Ideal.Quotient.mk L (b.equivFun (a • y) i) = 0
    rw [← IsScalarTower.algebraMap_smul S a, map_smul, Pi.smul_apply, smul_eq_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

/-- Coordinates after principal reduction of a free module over a scalar algebra. -/
def residueCoordinatesEquiv : (M ⧸ U) ≃ₗ[B] (ι → S ⧸ L) :=
  (Submodule.quotEquivOfEq _ _ (ker_residueCoordinates b a).symm).trans
    ((residueCoordinates b a).quotKerEquivOfSurjective (residueCoordinates_surjective b a))

theorem residueCoordinatesEquiv_mk (x : M) (i : ι) :
    residueCoordinatesEquiv b a (Submodule.Quotient.mk x) i =
      Ideal.Quotient.mk L (b.equivFun x i) := by rfl

/-- Prime power reduction, in the normalization using ideal powers. -/
def primeCoordinatesEquiv (p r : ℕ) :
    (M ⧸ (span {(p : B)} ^ r : Ideal B) • (⊤ : Submodule B M)) ≃ₗ[B]
      (ι → S ⧸ span {(p : S)} ^ r) :=
  (Submodule.quotEquivOfEq _ _ (congrArg (fun I : Ideal B ↦ I • (⊤ : Submodule B M))
    (Ideal.span_singleton_pow (p : B) r))).trans
      ((residueCoordinatesEquiv b ((p : B) ^ r)).trans (LinearEquiv.piCongrRight fun _ ↦
        (Ideal.quotientEquivAlgOfEq B
          (by rw [Ideal.span_singleton_pow, map_pow, map_natCast])).toLinearEquiv))

theorem primeCoordinatesEquiv_mk (p r : ℕ) (x : M) (i : ι) :
    primeCoordinatesEquiv (B := B) b p r (Submodule.Quotient.mk x) i =
      Ideal.Quotient.mk (span {(p : S)} ^ r) (b.equivFun x i) := by rfl

end TauCeti.Prismatic.Nygaard
