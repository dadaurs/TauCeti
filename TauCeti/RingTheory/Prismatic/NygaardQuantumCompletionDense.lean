/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradeFibre
public import TauCeti.RingTheory.Prismatic.NygaardQuantumKernel

-- Use the residue algebra induced by the original map of prisms.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Residue grades from dense polynomial steps

One can calculate residue grades before completing any of the
individual steps. If the integral steps are the closures of images
under a flat exhaustion, saturation of those images implies
saturation of the integral steps.
-/

public noncomputable section

open Ideal

universe u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type u} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation)

local notation "K" => (R ⧸ P.ideal)
local notation "δ" => d.map f
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "φ" => DeltaRing.frobenius p A
local notation "V" => twist φ L
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "σ" => Ideal.Quotient.factor (le_sup_right : P.ideal ≤ I)
local notation "F" => Ideal.Quotient.factor (le_sup_right :
  span (singleton (Orientation.gen δ)) ≤ J)

attribute [local instance] weightResidueAlgebra stepAlgebra

variable {U : Type u} [AddCommGroup U] [Module (R ⧸ P.ideal) U]
  (b : FlatExhaustion (p : R ⧸ P.ideal) U (A ⧸ span {(d.map f).gen}))

/-- Each step consists of the elements admitting arbitrarily accurate
lifts from the corresponding stage of the uncompleted module. -/
@[expose] def PresentsClosedSteps (C : ℕ → Submodule A V) : Prop :=
  ∀ n (x : L), x ∈ C n ↔ ∀ m : ℕ, ∃ y ∈ (b.step n).map b.map, (p : L) ^ m ∣ x - y

namespace PresentsClosedSteps

variable {f d b} {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A)
  (A ⧸ span {(d.map f).gen}))} (hc : f.PresentsClosedSteps d b C)

include hc

theorem mono : Monotone C := by
  intro i j hij x hx
  apply (hc j x).mpr
  intro m
  obtain ⟨y, hy, h⟩ := (hc i x).mp hx m
  exact ⟨y, Submodule.map_mono (b.mono hij) hy, h⟩

theorem residue (n : ℕ) (z : A ⧸ J) :
    (∃ x ∈ C n, F (show L from x) = z) ↔ ∃ y ∈ (b.step n).map b.map, F y = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := (hc n x).mp hx 1
    rw [pow_one] at he
    have h : F ((show L from x) - y) = 0 := (factor_zero_iff p _).mpr he
    rw [map_sub, sub_eq_zero] at h
    exact ⟨y, hy, h.symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (hc n y).mpr fun m ↦ ⟨y, hy, by rw [sub_self]; exact dvd_zero _⟩, rfl⟩

theorem regular (ht : P.IsTransversal) (hu : Q.IsTransversal) (n : ℕ) :
    IsSMulRegular (V ⧸ C n) (p : A) := by
  have hl : IsLeftRegular (p : L) := by
    have h := Q.isTransversal_iff.mp hu
    rwa [(δ).ideal_eq] at h
  have hv : IsSMulRegular L (p : K) := by
    intro x y h
    apply hl
    simpa only [Algebra.smul_def, map_natCast] using h
  have hs := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
    (b.saturated (P.isTransversal_iff.mp ht) hv n)
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro x hx
  apply (hc n x).mpr
  intro m
  obtain ⟨y, hy, z, he⟩ := (hc n _).mp hx (m + 1)
  have he' := (congrArg (fun a : L ↦ a - y) (f.step_smul_natCast d x)).symm.trans he
  change (p : K) • (show L from x) - y = _ at he'
  rw [Algebra.smul_def, map_natCast, pow_succ', mul_assoc] at he'
  have h : (p : K) • ((show L from x) - (p : L) ^ m * z) = y := by
    rw [Algebra.smul_def, map_natCast, mul_sub, ← he', sub_sub_cancel]
  refine ⟨_, hs _ ?_, z, sub_sub_cancel _ _⟩
  rwa [h]

/-- Flatness of the residue grades only requires a presentation by
closure, even when the uncompleted step has a smaller image. -/
def residueGrades (ht : P.IsTransversal) (hu : Q.IsTransversal) :
    f.ResidueGrades d C := by
  let q := (F).toAddMonoidHom
  have hσ : Function.Surjective (σ) := Ideal.Quotient.factor_surjective le_sup_right
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective le_sup_right
  have hz : σ (p : K) = 0 := by
    rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (I)), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (mem_span_singleton_self _)
  have hk (x : L) (hx : q x = 0) : ∃ y, (p : K) • y = x := by
    obtain ⟨y, hy⟩ := (factor_zero_iff p x).mp hx
    exact ⟨y, by rw [Algebra.smul_def, map_natCast, ← hy]⟩
  have hl (r : K) (x : L) : q (r • x) = σ r • q x := by
    change F (r • x) = σ r • F x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [f.stepAlgebra_smul d, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
      Ideal.Quotient.factor_mk, f.weightResidue_smul]
  let W := fun n ↦ reducedStep (σ) hσ q hl ((b.step n).map b.map)
  have hflat := b.flat_reduction (σ) hσ q hl (P.isTransversal_iff.mp ht) hz hq hk
  have hw (n : ℕ) (y : A ⧸ J) :
      y ∈ W n ↔ ∃ x ∈ C n, F (show L from x) = y :=
    (mem_reducedStep _ _ _ _ _ _).trans (hc.residue n y).symm
  have hm : Monotone W := by
    intro i j hij y hy
    obtain ⟨x, hx, rfl⟩ := (hw _ _).mp hy
    exact (hw _ _).mpr ⟨x, hc.mono hij hx, rfl⟩
  refine ⟨hc.regular ht hu, W, hw, hm, ?_, hflat.2.1 0, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := b.surjective_reduction (σ) q hl hz hq y
    obtain ⟨n, hn⟩ := b.exhaustive x
    exact ⟨n, (mem_reducedStep _ _ _ _ _ _).mpr ⟨b.map x, ⟨x, hn, rfl⟩, rfl⟩⟩
  · intro n
    have := hflat.2.2 n
    have := hflat.2.2 (n + 1)
    exact flat_grade_of_flat_cokernels (hm n.le_succ)

end PresentsClosedSteps

end TauCeti.Prism.Hom
