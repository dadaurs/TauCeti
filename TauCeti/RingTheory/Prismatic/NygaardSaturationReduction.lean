/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reduction of a pair of consecutive Nygaard ideals

The relevant condition is the intersection formula for the larger step.
Reduction gives the quotient of the two image ideals. There is no requirement
that Frobenius descend to the coefficient quotient.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {B : Type*} [CommRing B] (I K L : Ideal B)

local notation "π" => Ideal.Quotient.mk I
local notation "K₀" => Ideal.map π K
local notation "L₀" => Ideal.map π L
local notation "G" => K ⧸ Submodule.comap (K.subtype) L
local notation "H" => K₀ ⧸ Submodule.comap (Submodule.subtype K₀) L₀

/-- Reduction on an ideal with target its actual image. -/
def stepReduction : K →ₗ[B] K₀ where
  toFun x := ⟨π x, mem_map_of_mem π x.property⟩
  map_add' _ _ := Subtype.ext (map_add π _ _)
  map_smul' _ _ := Subtype.ext (map_mul π _ _)

theorem stepReduction_surjective : Function.Surjective (stepReduction I K) := by
  intro x
  obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp
    x.property
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

theorem ker_stepReduction (h : I ⊓ K = I * K) :
    LinearMap.ker (stepReduction I K) = I • (⊤ : Submodule B K) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_smul_top_iff, smul_eq_mul, ← h]
  change stepReduction I K x = 0 ↔ (x : B) ∈ I ∧ (x : B) ∈ K
  rw [and_iff_left x.property, ← Subtype.coe_inj]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Reduction from a graded piece to the subquotient in the reduced ring. -/
def gradeReduction : G →ₗ[B] H :=
  (Submodule.comap K.subtype L).liftQ
    ((((Submodule.comap (Submodule.subtype K₀) L₀).mkQ).restrictScalars B).comp
      (stepReduction I K)) fun x hx ↦
    by
      change (Submodule.Quotient.mk (stepReduction I K x) : H) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact (show π x.val ∈ L₀ from mem_map_of_mem π hx)

theorem gradeReduction_mk (x : K) :
    gradeReduction I K L (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (stepReduction I K x) := by rfl

theorem gradeReduction_surjective : Function.Surjective (gradeReduction I K L) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | «H» y =>
    obtain ⟨x, rfl⟩ := stepReduction_surjective I K y
    exact ⟨_, gradeReduction_mk I K L x⟩

/-- The obstruction to strictness vanishes under the intersection formula. -/
theorem ker_gradeReduction (hl : L ≤ K) (h : I ⊓ K = I * K) :
    LinearMap.ker (gradeReduction I K L) = I • (⊤ : Submodule B G) := by
  let q := (Submodule.comap K.subtype L).mkQ
  have ht : (⊤ : Submodule B G) = Submodule.map q ⊤ := by
    rw [Submodule.map_top, eq_comm, LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective _
  rw [ht, ← Submodule.map_smul'', ← ker_stepReduction I K h]
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · induction z using Submodule.Quotient.induction_on with
    | «H» x =>
      rw [gradeReduction_mk, Submodule.Quotient.mk_eq_zero]
      intro hx
      have hm : (x : B) ∈ L ⊔ I := mem_quotient_iff_mem_sup.mp
        (show π x.val ∈ L₀ from hx)
      obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp hm
      let y : K := ⟨b, hl hb⟩
      have hq : q y = 0 := by
        change (Submodule.Quotient.mk y : G) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact hb
      refine ⟨x - y, LinearMap.mem_ker.mpr ?_, by rw [map_sub, hq, sub_zero]; rfl⟩
      apply Subtype.ext
      change π (x.val - b) = 0
      rw [← he, add_sub_cancel_left, Ideal.Quotient.eq_zero_iff_mem]
      exact hc
  · rintro ⟨x, hx, rfl⟩
    change gradeReduction I K L (Submodule.Quotient.mk x) = 0
    rw [gradeReduction_mk, LinearMap.mem_ker.mp hx]
    rfl

/-- Reducing the graded piece agrees with grading the image filtration. -/
def gradeReductionEquiv (hl : L ≤ K) (h : I ⊓ K = I * K) :
    (G ⧸ I • (⊤ : Submodule B G)) ≃ₗ[B] H :=
  (Submodule.quotEquivOfEq _ _ (ker_gradeReduction I K L hl h).symm).trans
    ((gradeReduction I K L).quotKerEquivOfSurjective (gradeReduction_surjective I K L))

theorem gradeReductionEquiv_mk (hl : L ≤ K) (h : I ⊓ K = I * K) (x : K) :
    gradeReductionEquiv I K L hl h (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (stepReduction I K x) := by rfl

end TauCeti.Prismatic.Nygaard
