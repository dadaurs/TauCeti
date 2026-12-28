/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedExhaustion
public import TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Completed exhaustions of the reduction of a prism

The input lives over the ordinary coefficient ring modulo the
orientation. Its steps can also be viewed with Frobenius-twisted
scalars. Saturation of those steps is a consequence of graded flatness
and transversality, independently of any Nygaard comparison.
-/

public noncomputable section

open Ideal

universe u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type u} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation)

local notation "K" => (R ⧸ P.ideal)
local notation "δ" => d.map f
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "φ" => DeltaRing.frobenius p A
local notation "V" => twist φ L

/-- The ordinary action of the coefficient ring on the reduction. -/
@[expose, instance_reducible] def stepAlgebra : Algebra K L :=
  (Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp (by
    rw [f.map_ideal_eq, (δ).ideal_eq]))).toAlgebra

attribute [local instance] stepAlgebra

theorem stepAlgebra_smul (r : R) (x : A) :
    Ideal.Quotient.mk P.ideal r • Ideal.Quotient.mk (span {(δ).gen}) x =
      Ideal.Quotient.mk (span {(δ).gen}) (f r * x) := by
  rw [Algebra.smul_def, map_mul]
  rfl

theorem step_smul_natCast (x : V) :
    (show L from (p : A) • x) = (p : K) • (show L from x) := by
  change Ideal.Quotient.mk _ (φ p) * (show L from x) = _
  rw [map_natCast, map_natCast, Algebra.smul_def, map_natCast]

variable {U : Type u} [AddCommGroup U] [Module (R ⧸ P.ideal) U]
  (b : FlatExhaustion (p : R ⧸ P.ideal) U (A ⧸ span {(d.map f).gen}))

/-- Compare the underlying sets. The left side carries the twisted
action of the prism, the right side the ordinary coefficient action. -/
@[expose] def PresentsSteps (C : ℕ → Submodule A V) : Prop :=
  ∀ n (x : V), x ∈ C n ↔ (show L from x) ∈ (b.step n).map b.map

variable {f d b}
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map f).gen}))}

theorem PresentsSteps.mono (hc : f.PresentsSteps d b C) : Monotone C := by
  intro n m h x hx
  exact (hc m x).mpr (Submodule.map_mono (b.mono h) ((hc n x).mp hx))

theorem PresentsSteps.regular (hc : f.PresentsSteps d b C)
    (ht : P.IsTransversal) (hu : Q.IsTransversal) (n : ℕ) :
    IsSMulRegular (V ⧸ C n) (p : A) := by
  have hl : IsLeftRegular (p : L) := by
    have h := Q.isTransversal_iff.mp hu
    rwa [(δ).ideal_eq] at h
  have hv : IsSMulRegular L (p : K) := by
    intro x y h
    apply hl
    simpa only [Algebra.smul_def, map_natCast] using h
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro x hx
  apply (hc n x).mpr
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
    (b.saturated (P.isTransversal_iff.mp ht) hv n)
  rw [← f.step_smul_natCast d x]
  exact (hc n _).mp hx

end TauCeti.Prism.Hom
