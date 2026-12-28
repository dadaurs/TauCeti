/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardPrismExhaustion
import TauCeti.RingTheory.Flat.Extensions
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Exhaustive filtrations on the residue fibre

The residue criterion asks for flatness of the associated grades on
the special fibre and saturation in the integral reduction. Both the
ambient flatness and the flatness of all cokernels then follow. The
criterion applies in particular to completed exhaustions.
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
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "σ" => Ideal.Quotient.factor (le_sup_right : P.ideal ≤ I)
local notation "F" => Ideal.Quotient.factor (le_sup_right :
  span (singleton (Orientation.gen δ)) ≤ J)

attribute [local instance] stepAlgebra

/-- A saturated family of integral steps whose images in the residue
module form an exhaustive increasing filtration with flat grades. -/
structure ResidueGrades [Algebra (R ⧸ I) (A ⧸ J)] (C : ℕ → Submodule A V) where
  regular : ∀ n, IsSMulRegular (V ⧸ C n) (p : A)
  step : ℕ → Submodule (R ⧸ I) (A ⧸ J)
  image : ∀ n y, y ∈ step n ↔ ∃ x ∈ C n, F (show L from x) = y
  mono : Monotone step
  exhaustive : ∀ y, ∃ n, y ∈ step n
  zero : Module.Flat (R ⧸ I) (step 0)
  grade : ∀ n, Module.Flat (R ⧸ I) ((step (n + 1)) ⧸ (step n).comap (step (n + 1)).subtype)

/-- With flat steps and flat cokernels, the individual grade is flat
because the next cokernel is flat. -/
theorem flat_grade_of_flat_cokernels {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    {N W : Submodule k M} (h : N ≤ W) [Module.Flat k (M ⧸ N)] [Module.Flat k (M ⧸ W)] :
    Module.Flat k (W ⧸ N.comap W.subtype) := by
  have he := Submodule.quotientQuotientEquivQuotient N W h
  have := Module.Flat.of_linearEquiv he
  have := Submodule.flat_of_flat_quotient (W.map N.mkQ)
  let q := N.mkQ.submoduleMap W
  have hk : LinearMap.ker q = N.comap W.subtype := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    exact Submodule.Quotient.mk_eq_zero _
  exact Module.Flat.of_linearEquiv ((q.quotKerEquivOfSurjective
    (N.mkQ.submoduleMap_surjective W)).symm.trans (Submodule.quotEquivOfEq _ _ hk)).symm

variable [Algebra (R ⧸ (span {(p : R)} ⊔ P.ideal))
    (A ⧸ (span {(p : A)} ⊔ span {(d.map f).gen}))]
  {U : Type u} [AddCommGroup U] [Module (R ⧸ P.ideal) U]
  {b : FlatExhaustion (p : R ⧸ P.ideal) U (A ⧸ span {(d.map f).gen})}
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map f).gen}))}

variable {f d}

/-- Reduce the integral filtration without any change of Frobenius scalars yet. -/
def PresentsSteps.toResidueGrades (hc : f.PresentsSteps d b C)
    (ht : P.IsTransversal) (hu : Q.IsTransversal)
    (hl : ∀ r x, F (r • x) = σ r • F x) : f.ResidueGrades d C := by
  let q := (F).toAddMonoidHom
  have hσ : Function.Surjective (σ) := Ideal.Quotient.factor_surjective le_sup_right
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective le_sup_right
  have hz : σ (p : K) = 0 := by
    rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (I)), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (mem_span_singleton_self _)
  have hk (x : L) (hx : q x = 0) : ∃ y, (p : K) • y = x := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : z ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp ha
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [Algebra.smul_def, map_natCast, map_add, map_mul, map_natCast,
      Ideal.Quotient.eq_zero_iff_mem.mpr hw, add_zero]
  let W := fun n ↦ reducedStep (σ) hσ q hl ((b.step n).map b.map)
  have hflat := b.flat_reduction (σ) hσ q hl (P.isTransversal_iff.mp ht) hz hq hk
  have hw (n : ℕ) (y : A ⧸ J) :
      y ∈ W n ↔ ∃ x ∈ (b.step n).map b.map, q x = y := mem_reducedStep _ _ _ _ _ _
  have hm : Monotone W := by
    intro i j hij y hy
    obtain ⟨x, hx, rfl⟩ := (hw _ _).mp hy
    apply (hw _ _).mpr
    exact ⟨x, Submodule.map_mono (b.mono hij) hx, rfl⟩
  refine ⟨hc.regular ht hu, W, ?_, hm, ?_, hflat.2.1 0, ?_⟩
  · intro n y
    rw [hw]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hc n x).mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hc n x).mp hx, rfl⟩
  · intro y
    obtain ⟨x, rfl⟩ := b.surjective_reduction (σ) q hl hz hq y
    obtain ⟨n, hn⟩ := b.exhaustive x
    exact ⟨n, (hw _ _).mpr ⟨b.map x, ⟨x, hn, rfl⟩, rfl⟩⟩
  · intro n
    have := hflat.2.2 n
    have := hflat.2.2 (n + 1)
    exact flat_grade_of_flat_cokernels (hm n.le_succ)

end TauCeti.Prism.Hom
