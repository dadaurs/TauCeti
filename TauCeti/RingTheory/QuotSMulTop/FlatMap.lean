/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Ideal.Maps

/-!
# Flatness of a ring map after principal reduction

Identify the reduction of the underlying module by a scalar with the
ring quotient by its image, linearly over the reduced base. This lets
one move between ring-homomorphism and module formulations of flatness
without requiring a fixed algebra structure on the codomain.
-/

public noncomputable section

open scoped Pointwise

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
  (r : R) (s : S) (hs : f r = s)

local notation "I" => Ideal.span {(r : R)}
local notation "J" => Ideal.span {(s : S)}

include hs in
theorem span_le_comap_of_apply_eq : (I) ≤ (J).comap f := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hs]
  exact Ideal.mem_span_singleton_self _

local notation "F" => Ideal.quotientMap (J) f (span_le_comap_of_apply_eq f r s hs)

/-- The module quotient by multiplication by a scalar agrees with the
ring quotient by its image, over the quotient of the base ring. -/
def quotSMulTopEquivQuotient :
    letI := f.toAlgebra
    letI := (F).toAlgebra
    QuotSMulTop r S ≃ₗ[R ⧸ I] (S ⧸ J) := by
  letI := f.toAlgebra
  letI := (F).toAlgebra
  haveI : IsScalarTower R (R ⧸ I) (S ⧸ J) := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R S (S ⧸ J), RingHom.algebraMap_toAlgebra,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
    exact Ideal.quotientMap_mk.symm
  let q := (Ideal.Quotient.mkₐ R (J)).toLinearMap
  have hk : r • (⊤ : Submodule R S) = LinearMap.ker q := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    change _ ↔ Ideal.Quotient.mk (J) x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simp [dvd_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hs, eq_comm]
  exact ((Submodule.quotEquivOfEq _ _ hk).trans
    (LinearMap.quotKerEquivOfSurjective q Ideal.Quotient.mk_surjective)).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

theorem quotSMulTopEquivQuotient_mk (x : S) :
    letI := f.toAlgebra
    letI := (F).toAlgebra
    quotSMulTopEquivQuotient f r s hs (Submodule.Quotient.mk x) = Ideal.Quotient.mk (J) x := by
  rfl

/-- Flatness of the induced ring homomorphism is equivalent to flatness
of the quotient of the original module. -/
theorem flat_quotientMap_iff_quotSMulTop :
    (F).Flat ↔ letI := f.toAlgebra
      Module.Flat (R ⧸ I) (QuotSMulTop r S) := by
  let := f.toAlgebra
  let := (F).toAlgebra
  exact (Module.Flat.equiv_iff (quotSMulTopEquivQuotient f r s hs)).symm

theorem flat_quotientMap_natCast_iff_quotSMulTop (n : ℕ) :
    (Ideal.quotientMap (Ideal.span {(n : S)}) f Ideal.span_natCast_le_comap).Flat ↔
      letI := f.toAlgebra
      Module.Flat (R ⧸ Ideal.span {(n : R)}) (QuotSMulTop (n : R) S) :=
  flat_quotientMap_iff_quotSMulTop f n n (map_natCast f n)

end RingHom
