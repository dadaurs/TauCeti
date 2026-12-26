/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.RingTheory.WittVector.Quotient

import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Defs

/-!
# Witt vectors of perfect rings and their reduction modulo `p`

For a perfect ring `A` with `p = 0`, the zeroth coordinate induces an isomorphism `W(A) ⧸ p ≃ A`
(`WittVector.quotientPEquivOfNatCastEqZero`). For objects `A` of the category `TauCeti.PerfAlg p` of
these rings, this file gives a name to the inverse isomorphism
`TauCeti.PerfAlg.toQuotientSpan A : A → W(A) ⧸ p`, with the instances that allow semilinear maps and
isomorphisms over it, and shows that it is natural in `A`. It is used to compare `A`-modules with
modules over `W(A) ⧸ p`, such as the determinant lines of filtrations of `W(A)`-modules. The ring
`W(A)` is `p`-adically complete, also if `A` is the zero ring
(`TauCeti.PerfAlg.isAdicComplete_wittVector`).

## Main declarations

* `TauCeti.PerfAlg.toQuotientSpan`: the isomorphism `A → W(A) ⧸ p`.
* `TauCeti.PerfAlg.toQuotientSpanEquiv`: the same as a semilinear equivalence.
* `TauCeti.PerfAlg.algebraMap_toQuotientSpan`: its naturality.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PerfAlg

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- The Witt vectors of a perfect ring in which `p = 0`, possibly zero, are `p`-adically
complete. -/
instance isAdicComplete_wittVector (A : PerfAlg.{u} p) :
    IsAdicComplete (Ideal.span {(p : 𝕎 A.obj)}) (𝕎 A.obj) := by
  cases subsingleton_or_nontrivial A.obj
  · infer_instance
  · have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr A.natCast_eq_zero
    infer_instance

/-- For a perfect ring `A` with `p = 0`, the isomorphism `A → W(A) ⧸ p` inverse to the zeroth Witt
coordinate `WittVector.quotientPEquivOfNatCastEqZero`, as a ring homomorphism. -/
noncomputable def toQuotientSpan (A : PerfAlg.{u} p) :
    A.obj →+* 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} :=
  (WittVector.quotientPEquivOfNatCastEqZero A.natCast_eq_zero).symm

/-- The isomorphism `A → W(A) ⧸ p` carries the zeroth coordinate of a Witt vector to its class. -/
@[simp]
theorem toQuotientSpan_coeff_zero (A : PerfAlg.{u} p) (x : 𝕎 A.obj) :
    A.toQuotientSpan (x.coeff 0) = Ideal.Quotient.mk _ x := by
  rw [toQuotientSpan, RingHom.coe_coe, RingEquiv.symm_apply_eq,
    WittVector.quotientPEquivOfNatCastEqZero_mk]

/-- The isomorphism `A → W(A) ⧸ p` and the zeroth coordinate `W(A) ⧸ p → A` are inverse to each
other. -/
instance (A : PerfAlg.{u} p) : RingHomInvPair A.toQuotientSpan
    (RingHomClass.toRingHom (WittVector.quotientPEquivOfNatCastEqZero A.natCast_eq_zero)) :=
  .of_ringEquiv_symm _

/-- The zeroth coordinate `W(A) ⧸ p → A` and the isomorphism `A → W(A) ⧸ p` are inverse to each
other. -/
instance (A : PerfAlg.{u} p) : RingHomInvPair
    (RingHomClass.toRingHom (WittVector.quotientPEquivOfNatCastEqZero A.natCast_eq_zero))
    A.toQuotientSpan :=
  .of_ringEquiv _

/-- The isomorphism `A → W(A) ⧸ p` as a semilinear equivalence. -/
noncomputable def toQuotientSpanEquiv (A : PerfAlg.{u} p) :
    A.obj ≃ₛₗ[A.toQuotientSpan] 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} :=
  (WittVector.quotientPEquivOfNatCastEqZero A.natCast_eq_zero).symm.toSemilinearEquiv

/-- The values of the semilinear equivalence `A ≃ W(A) ⧸ p` are those of the ring homomorphism. -/
@[simp]
theorem toQuotientSpanEquiv_apply (A : PerfAlg.{u} p) (a : A.obj) :
    A.toQuotientSpanEquiv a = A.toQuotientSpan a :=
  (rfl)

/-- The projection `W(A) → W(A) ⧸ p` is the zeroth coordinate followed by `A → W(A) ⧸ p`. -/
instance (A : PerfAlg.{u} p) : RingHomCompTriple (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj)
    A.toQuotientSpan (algebraMap (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})) :=
  ⟨RingHom.ext A.toQuotientSpan_coeff_zero⟩

/-- The isomorphisms `A → W(A) ⧸ p` are natural: for a map `f : A ⟶ B` they carry `f` to the map
`W(A) ⧸ p → W(B) ⧸ p` induced by `W(f)`. -/
theorem algebraMap_toQuotientSpan {A B : PerfAlg.{u} p} (f : A ⟶ B) [Algebra (𝕎 A.obj) (𝕎 B.obj)]
    (halg : algebraMap (𝕎 A.obj) (𝕎 B.obj) = WittVector.map f.hom.hom)
    [Algebra (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}) (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)})]
    [IsScalarTower (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
      (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)})] (a : A.obj) :
    algebraMap (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}) (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)})
      (A.toQuotientSpan a) = B.toQuotientSpan (f.hom.hom a) := by
  obtain ⟨x, rfl⟩ := WittVector.constantCoeff_surjective p a
  rw [WittVector.constantCoeff_apply, toQuotientSpan_coeff_zero, ← WittVector.map_coeff,
    toQuotientSpan_coeff_zero, ← halg, ← Ideal.Quotient.algebraMap_eq,
    ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝕎 A.obj) (𝕎 B.obj)]

end TauCeti.PerfAlg
