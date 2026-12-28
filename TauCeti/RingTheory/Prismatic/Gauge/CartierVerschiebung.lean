/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierCriterion
public import Mathlib.RingTheory.WittVector.Domain
public import Mathlib.RingTheory.WittVector.Identities

/-!
# Hodge–Tate maps and Verschiebung

Vanishing of the constant Witt coordinate on a generalized divisor
is equivalent to a unique factorization through Verschiebung by a
Frobenius-semilinear map. This is the algebra of the Hodge–Tate
locus of Bhatt, *Prismatic F-gauges*, Construction 5.1.13.
-/

public noncomputable section

namespace TauCeti.Prismatic.WCart

open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "A" => WittVector p R
local notation "F" => (WittVector.frobenius : A →+* A)

variable {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  (α : I →ₗ[WittVector p R] WittVector p R)

/-- Hodge–Tate condition on a generalized divisor. -/
def IsHodgeTate : Prop := ∀ i, (α i).coeff 0 = 0

/-- The constant coordinate vanishes exactly when a unique semilinear
lift through Verschiebung exists. -/
theorem isHodgeTate_iff_existsUnique :
    IsHodgeTate α ↔ ∃! g : I →ₛₗ[F] A, ∀ i, verschiebung (g i) = α i := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, _⟩ i ↦ by rw [← hg, verschiebung_coeff_zero]⟩
  let g (i : I) : A := (α i).shift 1
  have hg (i : I) : verschiebung (g i) = α i := by
    ext n
    cases n with
    | zero => rw [verschiebung_coeff_zero, h i]
    | succ n =>
      rw [verschiebung_coeff_succ]
      exact congrArg (α i).coeff (Nat.one_add n)
  refine ⟨{ toFun := g
            map_add' := fun i j ↦ (verschiebung_injective p R) (by
              rw [map_add, hg, hg, hg, map_add])
            map_smul' := fun c i ↦ (verschiebung_injective p R) (by
              rw [smul_eq_mul, mul_comm, verschiebung_mul_frobenius, hg, hg,
                map_smul, smul_eq_mul, mul_comm]) }, hg, ?_⟩
  exact fun f hf ↦ LinearMap.ext fun i ↦ (verschiebung_injective p R) ((hf i).trans (hg i).symm)

/-- In the Hodge–Tate locus the zeroth coefficients of the lift suffice. -/
theorem isCartierWitt_iff_lift (h : IsNilpotent (p : R)) (g : I →ₛₗ[F] A)
    (hg : ∀ i, verschiebung (g i) = α i) :
    IsCartierWitt α ↔ Ideal.span (Set.range fun i ↦ (g i).coeff 0) = ⊤ := by
  have he : (fun i ↦ (g i).coeff 0) = (fun i ↦ (α i).coeff 1) := by
    funext i
    rw [← hg, verschiebung_coeff_succ]
  rw [he]
  exact ⟨fun ha ↦ ha.generates, fun h' ↦ ⟨h, fun i ↦ by
    rw [← hg, verschiebung_coeff_zero]
    exact ⟨1, pow_one _⟩, h'⟩⟩

/-- Stabilizing the standard Hodge–Tate point amounts to lying in the
kernel of the multiplicative Frobenius. -/
theorem stabilizes_verschiebung_one_iff (x : A) :
    verschiebung (1 : A) * x = verschiebung 1 ↔ F x = 1 := by
  rw [← verschiebung_mul_frobenius, one_mul, (verschiebung_injective p R).eq_iff]

end TauCeti.Prismatic.WCart
