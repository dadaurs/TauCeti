/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.Topology.Category.LightProfinite.Sequence.Smash

/-!
# Addition on the convergent sequence

Addition of natural numbers extends to a continuous map `ℕ∪{∞} × ℕ∪{∞} ⟶ ℕ∪{∞}` that sends a pair
to `∞` as soon as one of its members is `∞`. It is the composite of the smash quotient
`TauCeti.sequenceSmash`, which identifies a pair `(m, n)` with the index `Nat.pair m n`, and the map
sending `Nat.pair m n` to `m + n`. It makes the convergent sequence a monoid object of light
profinite spaces.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj OnePoint

universe u

namespace TauCeti

/-- The addition map on the indices of pairs, extended to infinity. -/
private noncomputable def unpairAddFun : OnePoint ℕ → OnePoint ℕ :=
  OnePoint.map fun n : ℕ ↦ n.unpair.fst + n.unpair.snd

private lemma continuous_unpairAddFun : Continuous unpairAddFun :=
  OnePoint.continuous_map continuous_of_discreteTopology (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite]
    refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun k ↦ ?_
    refine (((Set.finite_Iic k).prod (Set.finite_Iic k)).preimage
      (f := Nat.unpair) Nat.pairEquiv.symm.injective.injOn).subset fun n hn ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic]
    omega)

/-- The map on the convergent sequence that sends the index of a pair of natural numbers to their
sum, and fixes infinity. -/
noncomputable def sequenceUnpairAdd : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom ⟨fun x ↦ liftedSequenceEquiv.symm (unpairAddFun (liftedSequenceEquiv x)),
    liftedSequenceEquiv.symm.continuous.comp
      (continuous_unpairAddFun.comp liftedSequenceEquiv.continuous)⟩

private lemma sequenceUnpairAdd_apply (x : liftedSequence.{u}) : sequenceUnpairAdd x =
    liftedSequenceEquiv.symm (unpairAddFun (liftedSequenceEquiv x)) := (rfl)

@[simp]
lemma sequenceUnpairAdd_sequencePoint (n : ℕ) :
    sequenceUnpairAdd (sequencePoint.{u} n) = sequencePoint (n.unpair.fst + n.unpair.snd) := by
  rw [sequenceUnpairAdd_apply, liftedSequenceEquiv_apply_point]
  exact liftedSequenceEquiv_symm_apply_coe _

@[simp]
lemma sequenceUnpairAdd_sequenceInfty :
    sequenceUnpairAdd sequenceInfty.{u} = sequenceInfty := by
  rw [sequenceUnpairAdd_apply, liftedSequenceEquiv_apply_infty]
  exact liftedSequenceEquiv_symm_apply_infty

@[reassoc (attr := simp)]
lemma inftyPoint_comp_sequenceUnpairAdd :
    inftyPoint.{u} ≫ sequenceUnpairAdd = inftyPoint := by
  ext x
  rw [ConcreteCategory.comp_apply, inftyPoint_apply, sequenceUnpairAdd_sequenceInfty]

/-- Addition on the convergent sequence, with `∞` as an absorbing element. -/
noncomputable def sequenceAdd : liftedSequence.{u} ⊗ liftedSequence ⟶ liftedSequence :=
  sequenceSmash ≫ sequenceUnpairAdd

@[reassoc]
lemma sequenceSmash_comp_sequenceUnpairAdd :
    sequenceSmash.{u} ≫ sequenceUnpairAdd = sequenceAdd := (rfl)

@[simp]
lemma sequenceAdd_point_point (m n : ℕ) :
    sequenceAdd (LightProfinite.prodMk (sequencePoint.{u} m) (sequencePoint n)) =
      sequencePoint (m + n) := by
  rw [← sequenceSmash_comp_sequenceUnpairAdd, ConcreteCategory.comp_apply]
  simp

@[simp]
lemma sequenceAdd_infty_left (y : liftedSequence.{u}) :
    sequenceAdd (LightProfinite.prodMk sequenceInfty y) = sequenceInfty := by
  rw [← sequenceSmash_comp_sequenceUnpairAdd, ConcreteCategory.comp_apply]
  simp

@[simp]
lemma sequenceAdd_infty_right (x : liftedSequence.{u}) :
    sequenceAdd (LightProfinite.prodMk x sequenceInfty) = sequenceInfty := by
  rw [← sequenceSmash_comp_sequenceUnpairAdd, ConcreteCategory.comp_apply]
  simp

/-- The initial point of the convergent sequence, as a morphism from the unit. -/
noncomputable def sequenceZero : 𝟙_ LightProfinite.{u} ⟶ liftedSequence :=
  CompHausLike.const _ (sequencePoint 0)

/-- The first point of the convergent sequence in a family is the initial point, up to the unit
isomorphism. -/
lemma leftUnitor_inv_comp_sequenceZero_whiskerRight (X : LightProfinite.{u}) :
    (λ_ X).inv ≫ sequenceZero ▷ X = sequenceHead X :=
  ConcreteCategory.hom_ext _ _ fun x ↦ (sequenceHead_apply x).symm

private lemma sequenceZero_whiskerRight_comp_sequenceAdd :
    sequenceZero.{u} ▷ liftedSequence ≫ sequenceAdd = (λ_ _).hom := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h x y
  have h : (λ_ liftedSequence.{u}).hom (LightProfinite.prodMk x y) = y := rfl
  have h₀ : sequenceZero.{u} x = sequencePoint 0 := rfl
  simp only [ConcreteCategory.comp_apply, LightProfinite.whiskerRight_prodMk, h, h₀]
  induction y using liftedSequence_cases <;> simp

private lemma whiskerLeft_sequenceZero_comp_sequenceAdd :
    liftedSequence ◁ sequenceZero.{u} ≫ sequenceAdd = (ρ_ _).hom := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h x y
  have h : (ρ_ liftedSequence.{u}).hom (LightProfinite.prodMk x y) = x := rfl
  have h₀ : sequenceZero.{u} y = sequencePoint 0 := rfl
  simp only [ConcreteCategory.comp_apply, LightProfinite.whiskerLeft_prodMk, h, h₀]
  induction x using liftedSequence_cases <;> simp

private lemma sequenceAdd_assoc : sequenceAdd.{u} ▷ liftedSequence ≫ sequenceAdd =
    (α_ _ _ _).hom ≫ liftedSequence ◁ sequenceAdd ≫ sequenceAdd := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h q z
  induction q using LightProfinite.prodMk_induction with | h x y
  have h : (α_ liftedSequence.{u} liftedSequence liftedSequence).hom
      (LightProfinite.prodMk (LightProfinite.prodMk x y) z) =
        LightProfinite.prodMk x (LightProfinite.prodMk y z) := rfl
  simp only [ConcreteCategory.comp_apply, LightProfinite.whiskerRight_prodMk, h,
    LightProfinite.whiskerLeft_prodMk]
  induction x using liftedSequence_cases <;> induction y using liftedSequence_cases <;>
    induction z using liftedSequence_cases <;> simp [add_assoc]

/-- The convergent sequence is a monoid object under addition, with `∞` as an absorbing element. -/
noncomputable instance : MonObj liftedSequence.{u} where
  one := sequenceZero
  mul := sequenceAdd
  one_mul := by exact sequenceZero_whiskerRight_comp_sequenceAdd
  mul_one := by exact whiskerLeft_sequenceZero_comp_sequenceAdd
  mul_assoc := by exact sequenceAdd_assoc

lemma liftedSequence_one_def : η[liftedSequence.{u}] = sequenceZero := (rfl)

lemma liftedSequence_mul_def : μ[liftedSequence.{u}] = sequenceAdd := (rfl)

/-- The successor map commutes with addition in the first variable. -/
lemma natShift_whiskerRight_comp_mul :
    natShift.{u} ▷ liftedSequence ≫ μ[liftedSequence] = μ[liftedSequence] ≫ natShift := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h x y
  simp only [liftedSequence_mul_def, ConcreteCategory.comp_apply,
    LightProfinite.whiskerRight_prodMk]
  induction x using liftedSequence_cases <;> induction y using liftedSequence_cases <;>
    simp [add_right_comm]

/-- The successor map commutes with addition in the second variable. -/
lemma whiskerLeft_natShift_comp_mul :
    liftedSequence ◁ natShift.{u} ≫ μ[liftedSequence] = μ[liftedSequence] ≫ natShift := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h x y
  simp only [liftedSequence_mul_def, ConcreteCategory.comp_apply, LightProfinite.whiskerLeft_prodMk]
  induction x using liftedSequence_cases <;> induction y using liftedSequence_cases <;>
    simp [add_assoc]

end TauCeti
