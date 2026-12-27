/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.LightProfinite.Sequence
public import Mathlib.Topology.Connected.Separation
public import TauCeti.Topology.Category.LightProfinite.Cartesian

import TauCeti.Topology.Compactification.OnePoint.Basic

/-!
# A universe-lifted convergent sequence

The finite points and limit point describe the lifted one-point compactification without
exposing its carrier presentation. Successor and the map `k ↦ ⌊k/2⌋` fix the limit point, and the
first point, taken as a constant family over a parameter space, is natural in the parameter. The
finite points are isolated, so a map into the sequence is continuous as soon as its
fibres over the finite points are clopen.
-/

public section

universe u

open CategoryTheory OnePoint Filter

namespace TauCeti

/-- The convergent sequence, with carrier lifted to the universe of the light profinite site. -/
noncomputable def liftedSequence : LightProfinite.{u} :=
  let e : ULift.{u} (OnePoint ℕ) ≃ₜ OnePoint ℕ := Homeomorph.ulift
  haveI := e.secondCountableTopology
  haveI := e.symm.totallyDisconnectedSpace
  LightProfinite.of (ULift.{u} (OnePoint ℕ))

/-- The underlying one-point compactification of the lifted sequence. -/
noncomputable def liftedSequenceEquiv : liftedSequence.{u} ≃ₜ OnePoint ℕ := Homeomorph.ulift

/-- The finite point of the convergent sequence indexed by `n`. -/
noncomputable def sequencePoint (n : ℕ) : liftedSequence.{u} := ULift.up (n : OnePoint ℕ)

/-- The limit point of the convergent sequence. -/
noncomputable def sequenceInfty : liftedSequence.{u} := ULift.up ∞

@[simp]
lemma liftedSequenceEquiv_apply_point (n : ℕ) :
    liftedSequenceEquiv (sequencePoint.{u} n) = n := by rfl

@[simp]
lemma liftedSequenceEquiv_apply_infty :
    liftedSequenceEquiv sequenceInfty.{u} = ∞ := by rfl

/-- Distinct indices give distinct finite points of the lifted sequence. -/
lemma sequencePoint_injective : Function.Injective sequencePoint.{u} := by
  intro m n h
  apply OnePoint.coe_injective
  simpa only [liftedSequenceEquiv_apply_point] using congrArg liftedSequenceEquiv h

@[simp]
lemma sequencePoint_inj {m n : ℕ} : sequencePoint.{u} m = sequencePoint n ↔ m = n :=
  sequencePoint_injective.eq_iff

@[simp]
lemma sequencePoint_ne_sequenceInfty (n : ℕ) : sequencePoint.{u} n ≠ sequenceInfty := by
  intro h
  apply OnePoint.coe_ne_infty n
  simpa only [liftedSequenceEquiv_apply_point, liftedSequenceEquiv_apply_infty] using
    congrArg liftedSequenceEquiv h

@[simp]
lemma sequenceInfty_ne_sequencePoint (n : ℕ) : sequenceInfty.{u} ≠ sequencePoint n :=
  (sequencePoint_ne_sequenceInfty n).symm

@[simp]
lemma liftedSequenceEquiv_symm_apply_coe (n : ℕ) :
    liftedSequenceEquiv.symm (n : OnePoint ℕ) = sequencePoint.{u} n := by rfl

@[simp]
lemma liftedSequenceEquiv_symm_apply_infty :
    liftedSequenceEquiv.symm ∞ = sequenceInfty.{u} := by rfl

/-- Every point of the sequence is finite or its limit point. -/
lemma liftedSequence_cases {P : liftedSequence.{u} → Prop}
    (hpoint : ∀ n, P (sequencePoint n)) (hinfty : P sequenceInfty) (x) : P x := by
  obtain ⟨x⟩ := x
  induction x using OnePoint.rec with
  | infty => exact hinfty
  | coe n => exact hpoint n

/-- The lifted sequence is also the one-point compactification of the lifted natural numbers. -/
noncomputable def liftedSequenceHomeomorph : liftedSequence.{u} ≃ₜ OnePoint (ULift.{u} ℕ) :=
  liftedSequenceEquiv.trans
    ((Homeomorph.ulift : ULift.{u} ℕ ≃ₜ ℕ).symm.onePointCongr)

@[simp↓]
lemma liftedSequenceHomeomorph_apply_sequencePoint (n : ℕ) :
    liftedSequenceHomeomorph (sequencePoint.{u} n) =
      (ULift.up n : ULift.{u} ℕ) := by rfl

@[simp↓]
lemma liftedSequenceHomeomorph_apply_infty :
    liftedSequenceHomeomorph sequenceInfty.{u} = ∞ := by rfl

/-- Successor on the finite terms of the lifted sequence, fixing infinity. -/
noncomputable def natShift : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom ⟨ULift.map (OnePoint.map Nat.succ), continuous_uliftMap _ <|
    OnePoint.continuous_map continuous_of_discreteTopology (by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
      exact Nat.succ_injective.tendsto_cofinite)⟩

@[simp↓]
lemma natShift_apply_sequencePoint (n : ℕ) :
    natShift (sequencePoint.{u} n) =
      sequencePoint (n + 1) := by rfl

@[simp↓]
lemma natShift_apply_infty :
    natShift sequenceInfty.{u} = sequenceInfty := by rfl

/-- The inclusion of the point at infinity in the lifted sequence. -/
noncomputable def inftyPoint : LightProfinite.of PUnit.{u + 1} ⟶ liftedSequence.{u} :=
  CompHausLike.const _ sequenceInfty

@[simp↓]
lemma inftyPoint_apply (x : LightProfinite.of PUnit.{u + 1}) :
    inftyPoint x = sequenceInfty.{u} := by rfl

@[reassoc (attr := simp)]
lemma inftyPoint_comp_natShift : inftyPoint.{u} ≫ natShift = inftyPoint := by
  ext x
  rfl

/-- The map `k ↦ ⌊k/2⌋` of the convergent sequence, fixing infinity. -/
noncomputable def natHalf : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom ⟨ULift.map (OnePoint.map fun n : ℕ ↦ n / 2), continuous_uliftMap _ <|
    OnePoint.continuous_map continuous_of_discreteTopology (by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
      refine Tendsto.cofinite_of_finite_preimage_singleton fun k ↦
        (Set.finite_Iic (2 * k + 1)).subset fun n hn ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
      simp only [Set.mem_Iic]
      omega)⟩

@[simp↓]
lemma natHalf_apply_sequencePoint (n : ℕ) :
    natHalf (sequencePoint.{u} n) = sequencePoint (n / 2) := by rfl

@[simp↓]
lemma natHalf_apply_infty : natHalf sequenceInfty.{u} = sequenceInfty := by rfl

@[reassoc (attr := simp)]
lemma inftyPoint_comp_natHalf : inftyPoint.{u} ≫ natHalf = inftyPoint := by
  ext x
  rfl

/-- Shifting twice before halving is shifting once after it. -/
lemma natShift_comp_natShift_comp_natHalf :
    natShift.{u} ≫ natShift ≫ natHalf = natHalf ≫ natShift := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  simp only [ConcreteCategory.comp_apply]
  induction p using liftedSequence_cases with
  | hpoint n =>
    rw [natShift_apply_sequencePoint, natShift_apply_sequencePoint, natHalf_apply_sequencePoint,
      natHalf_apply_sequencePoint, natShift_apply_sequencePoint]
    exact congrArg _ (by omega)
  | hinfty => rw [natShift_apply_infty, natShift_apply_infty, natHalf_apply_infty,
      natShift_apply_infty]

section SequenceHead

open MonoidalCategory CartesianMonoidalCategory

/-- The first point of the convergent sequence, as a family over `X`. -/
noncomputable def sequenceHead (X : LightProfinite.{u}) : X ⟶ liftedSequence ⊗ X :=
  lift (CompHausLike.const X (sequencePoint.{u} 0)) (𝟙 X)

@[simp]
lemma sequenceHead_apply {X : LightProfinite.{u}} (x : X) :
    sequenceHead X x = LightProfinite.prodMk (sequencePoint 0) x := (rfl)

/-- The first point of the convergent sequence is natural in the parameter space. -/
@[reassoc]
lemma sequenceHead_comp_whiskerLeft {X Y : LightProfinite.{u}} (g : X ⟶ Y) :
    sequenceHead X ≫ (liftedSequence ◁ g) = g ≫ sequenceHead Y := (rfl)

end SequenceHead

/-- Finite points of the lifted sequence are isolated. -/
lemma isClopen_singleton_sequencePoint (j : ℕ) :
    IsClopen ({sequencePoint.{u} j} : Set liftedSequence.{u}) := by
  have h : ({sequencePoint.{u} j} : Set liftedSequence.{u}) =
      liftedSequenceEquiv ⁻¹' {(j : OnePoint ℕ)} := by
    ext p
    induction p using liftedSequence_cases with
    | hinfty => simp [(sequencePoint_ne_sequenceInfty j).symm]
    | hpoint n => simp
  rw [h]
  exact ⟨isClosed_singleton.preimage liftedSequenceEquiv.continuous,
    (OnePoint.isOpen_singleton_coe.mpr (isOpen_discrete _)).preimage
      liftedSequenceEquiv.continuous⟩

/-- A map into the lifted sequence is continuous when its fibres over the finite points are
clopen. -/
lemma continuous_of_isClopen_preimage_sequencePoint {W : Type*} [TopologicalSpace W]
    {f : W → liftedSequence.{u}} (h : ∀ k, IsClopen (f ⁻¹' {sequencePoint k})) :
    Continuous f := by
  have hc : Continuous (liftedSequenceEquiv ∘ f) :=
    OnePoint.continuous_iff_isClopen_preimage_coe.mpr fun k ↦ by
      convert h k using 1
      ext w
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
      rw [← liftedSequenceEquiv_apply_point.{u}, liftedSequenceEquiv.injective.eq_iff]
  exact (liftedSequenceEquiv.symm.continuous.comp hc).congr fun w ↦
    liftedSequenceEquiv.symm_apply_apply (f w)

end TauCeti
