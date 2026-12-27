/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Orientation.Transition
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Trivializing the conormal module of an oriented prism

The chosen generator of the prism ideal identifies the quotient ring
with the conormal module. Changing the generator changes this identification
by the transition unit reduced modulo the ideal.
-/

public noncomputable section

namespace TauCeti.Prism.Orientation

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (d e : Orientation P)

/-- The class of the generator modulo the square of the prism ideal. -/
@[expose] def conormalGen : P.ideal.Cotangent :=
  P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩

theorem smul_conormalGen (a : A) :
    a • d.conormalGen = P.ideal.toCotangent ⟨a * d.gen, Ideal.mul_mem_left _ _ d.gen_mem⟩ :=
  (map_smul P.ideal.toCotangent a ⟨d.gen, d.gen_mem⟩).symm

theorem smul_conormalGen_eq_zero_iff (a : A) :
    a • d.conormalGen = 0 ↔ a ∈ P.ideal := by
  rw [smul_conormalGen, Ideal.toCotangent_eq_zero]
  change a * d.gen ∈ P.ideal ^ 2 ↔ a ∈ P.ideal
  rw [pow_two, d.ideal_eq, Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [← d.isRegular.right ((mul_comm x d.gen).trans h)]
    exact hx
  · intro ha
    exact ⟨a, ha, mul_comm _ _⟩

theorem conormalGen_bijective :
    Function.Bijective (LinearMap.toSpanSingleton (A ⧸ P.ideal) _ d.conormalGen) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (d.smul_conormalGen_eq_zero_iff a).mp
    rw [← IsScalarTower.algebraMap_smul (A := A ⧸ P.ideal)]
    exact hx
  · intro y
    obtain ⟨x, rfl⟩ := P.ideal.toCotangent_surjective y
    have h : (x : A) ∈ Ideal.span {d.gen} := d.ideal_eq ▸ x.property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h
    refine ⟨algebraMap A (A ⧸ P.ideal) a, ?_⟩
    change algebraMap A (A ⧸ P.ideal) a • d.conormalGen = _
    rw [IsScalarTower.algebraMap_smul, smul_conormalGen]
    exact congrArg P.ideal.toCotangent (Subtype.ext ha)

/-- The conormal line with its chosen frame. -/
@[expose] def conormalEquiv : (A ⧸ P.ideal) ≃ₗ[A ⧸ P.ideal] P.ideal.Cotangent :=
  LinearEquiv.ofBijective _ d.conormalGen_bijective

theorem conormalEquiv_apply (x : A ⧸ P.ideal) : d.conormalEquiv x = x • d.conormalGen := rfl

@[simp] theorem conormalEquiv_one : d.conormalEquiv 1 = d.conormalGen :=
  by rw [conormalEquiv_apply, one_smul]

theorem ratio_smul_conormalGen : (d.ratio e : A) • e.conormalGen = d.conormalGen := by
  rw [smul_conormalGen, conormalGen]
  exact congrArg P.ideal.toCotangent (Subtype.ext (d.ratio_mul_gen e))

theorem conormalEquiv_change (x : A ⧸ P.ideal) :
    d.conormalEquiv x = e.conormalEquiv (algebraMap A (A ⧸ P.ideal) (d.ratio e) * x) := by
  rw [conormalEquiv_apply, conormalEquiv_apply, mul_comm, mul_smul,
    IsScalarTower.algebraMap_smul, ratio_smul_conormalGen]

theorem conormalEquiv_symm_apply (x : A ⧸ P.ideal) :
    e.conormalEquiv.symm (d.conormalEquiv x) =
      algebraMap A (A ⧸ P.ideal) (d.ratio e) * x := by
  rw [d.conormalEquiv_change e, LinearEquiv.symm_apply_apply]

end TauCeti.Prism.Orientation
