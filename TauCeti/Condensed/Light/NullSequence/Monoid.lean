/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mon
public import TauCeti.Condensed.Light.NullSequence.Tensor
public import TauCeti.Topology.Category.LightProfinite.Sequence.Add

import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.CategoryTheory.Monoidal.Epi

/-!
# The null-sequence algebra

Let `e₀, e₁, …` be the finite generators of the null-sequence module `nullSeq R`, so that `eₙ` tends
to zero. The products `eᵢ * eⱼ = eᵢ₊ⱼ` define the structure of a monoid object on `nullSeq R`, with
unit `e₀`. It extends the polynomial algebra on the variable `e₁`. The null shift `eₙ ↦ eₙ₊₁` is the
multiplication by `e₁`. Hence it commutes with the multiplications on both sides
(`TauCeti.nullShift_whiskerRight_comp_mul`, `TauCeti.whiskerLeft_nullShift_comp_mul`).
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory MonObj LightCondensed

namespace TauCeti

variable (R : Type u) [CommRing R]

local notation "F" => lightProfiniteToLightCondSet ⋙ free R
local notation "C" => liftedSequence
local notation "q₀" => NatTrans.app (toReducedLightFree R) (Under.mk inftyPoint)

/-- The multiplication of the null-sequence algebra, characterized by `eᵢ * eⱼ = eᵢ₊ⱼ`. -/
noncomputable def nullSeqMul : nullSeq R ⊗ nullSeq R ⟶ nullSeq R :=
  (nullSeqTensorIso R).hom ≫
    (reducedLightFree R).map (Under.homMk sequenceUnpairAdd inftyPoint_comp_sequenceUnpairAdd)

/-- The free module on the convergent sequence is a monoid object, by the addition of indices. -/
private noncomputable abbrev freeSequenceMon : MonObj ((F).obj C) := (F).monObjObj C

attribute [local instance] freeSequenceMon

private lemma tensorHom_comp_nullSeqMul :
    (q₀ ⊗ₘ q₀) ≫ nullSeqMul R = μ[(F).obj C] ≫ q₀ := by
  have h := (toReducedLightFree R).naturality
    (Under.homMk (U := Under.mk inftyPoint) (V := Under.mk inftyPoint) sequenceUnpairAdd
      inftyPoint_comp_sequenceUnpairAdd)
  rw [Functor.obj.μ_def, liftedSequence_mul_def, nullSeqMul,
    tensorHom_toReducedLightFree_comp_nullSeqTensorIso_hom_assoc, ← h,
    ← sequenceSmash_comp_sequenceUnpairAdd, Functor.map_comp, assoc, assoc]
  rfl

private instance epi_toReducedLightFree : Epi q₀ :=
  epi_of_isColimit_cofork (toReducedLightFreeIsCokernel R (Under.mk inftyPoint))

private instance epi_tensorHom_toReducedLightFree : Epi (q₀ ⊗ₘ q₀) :=
  epi_tensorHom _ _

private instance epi_tensorHom_tensorHom_toReducedLightFree : Epi ((q₀ ⊗ₘ q₀) ⊗ₘ q₀) :=
  epi_tensorHom _ _

/-- The null-sequence algebra: the null-sequence module with the products `eᵢ * eⱼ = eᵢ₊ⱼ` and the
unit `e₀`. -/
@[no_expose]
noncomputable instance : MonObj (nullSeq R) :=
  .ofEpi (G := (F).obj C) q₀ (nullSeqMul R) (by exact tensorHom_comp_nullSeqMul R)

/-- The multiplication of the null-sequence algebra is `TauCeti.nullSeqMul`. -/
lemma nullSeq_mul_def : μ[nullSeq R] = nullSeqMul R := (rfl)

/-- The unit of the null-sequence algebra is the generator `e₀`. -/
lemma nullSeq_one_def : η[nullSeq R] =
    (Functor.LaxMonoidal.ε F ≫ (F).map sequenceZero) ≫ q₀ := (rfl)

/-- The multiplication of the null-sequence algebra is induced by addition of indices. -/
@[reassoc]
lemma tensorHom_toReducedLightFree_comp_mul :
    (q₀ ⊗ₘ q₀) ≫ μ[nullSeq R] = Functor.LaxMonoidal.μ F C C ≫ (F).map sequenceAdd ≫ q₀ := by
  rw [nullSeq_mul_def, tensorHom_comp_nullSeqMul, Functor.obj.μ_def, liftedSequence_mul_def, assoc]

/-- The null shift commutes with the multiplications on the right. -/
lemma nullShift_whiskerRight_comp_mul :
    nullShift R ▷ nullSeq R ≫ μ[nullSeq R] = μ[nullSeq R] ≫ nullShift R := by
  have hs := toReducedLightFree_comp_nullShift R
  have h : (F).map natShift ▷ (F).obj C ≫ μ[(F).obj C] = μ[(F).obj C] ≫ (F).map natShift := by
    rw [Functor.obj.μ_def, Functor.LaxMonoidal.μ_natural_left_assoc, ← (F).map_comp,
      natShift_whiskerRight_comp_mul, (F).map_comp, assoc]
  rw [nullSeq_mul_def, ← cancel_epi (q₀ ⊗ₘ q₀), reassoc_of% tensorHom_comp_nullSeqMul R, hs,
    tensorHom_comp_whiskerRight_assoc, hs]
  refine (congrArg (· ≫ nullSeqMul R) (whiskerRight_comp_tensorHom _ _ _).symm).trans ?_
  rw [assoc, tensorHom_comp_nullSeqMul]
  exact (reassoc_of% h) q₀

/-- The null shift commutes with the multiplications on the left. -/
lemma whiskerLeft_nullShift_comp_mul :
    nullSeq R ◁ nullShift R ≫ μ[nullSeq R] = μ[nullSeq R] ≫ nullShift R := by
  have hs := toReducedLightFree_comp_nullShift R
  have h : (F).obj C ◁ (F).map natShift ≫ μ[(F).obj C] = μ[(F).obj C] ≫ (F).map natShift := by
    rw [Functor.obj.μ_def, Functor.LaxMonoidal.μ_natural_right_assoc, ← (F).map_comp,
      whiskerLeft_natShift_comp_mul, (F).map_comp, assoc]
  rw [nullSeq_mul_def, ← cancel_epi (q₀ ⊗ₘ q₀), reassoc_of% tensorHom_comp_nullSeqMul R, hs,
    tensorHom_comp_whiskerLeft_assoc, hs]
  refine (congrArg (· ≫ nullSeqMul R) (whiskerLeft_comp_tensorHom _ _ _).symm).trans ?_
  rw [assoc, tensorHom_comp_nullSeqMul]
  exact (reassoc_of% h) q₀

end TauCeti
