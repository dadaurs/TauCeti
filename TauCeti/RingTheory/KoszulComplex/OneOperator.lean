/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# The one-operator Koszul complex

Read the integral Koszul complex of one operator in its two nonzero
coordinates, at the empty set and at the singleton.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory TauCeti.ExteriorAlgebra

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (D : Module.End R M)

/-- The Koszul complex attached to a single endomorphism. -/
abbrev oneOperatorKoszul :=
  koszulCochainComplex (fun _ : Fin 1 ↦ D) (fun _ _ _ ↦ Commute.refl D)

private theorem fin_one_cases (s : Finset (Fin 1)) : s = ∅ ∨ s = {0} := by
  by_cases h : (0 : Fin 1) ∈ s
  · right
    ext i
    fin_cases i
    simp [h]
  · left
    ext i
    fin_cases i
    simp [h]

theorem oneOperatorKoszul_subsingleton (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    Subsingleton ((oneOperatorKoszul D).X n) := by
  constructor
  intro x y
  apply Subtype.ext
  funext s
  have h : (s.card : ℤ) ≠ n := by
    rcases fin_one_cases s with rfl | rfl <;> simp [Ne.symm h₀, Ne.symm h₁]
  exact ((mem_koszulCochainsInt.mp x.property) s h).trans
    ((mem_koszulCochainsInt.mp y.property) s h).symm

/-- Evaluation at the unique subset of a prescribed cardinality. -/
def oneOperatorCoord {n : ℤ} (s : Finset (Fin 1)) (hs : (s.card : ℤ) = n) :
    (oneOperatorKoszul D).X n ≃ₗ[R] M where
  toFun x := x.val s
  invFun m := ⟨Pi.single s m, mem_koszulCochainsInt.mpr fun t ht ↦
    Pi.single_eq_of_ne (show t ≠ s from fun h ↦ ht (h ▸ hs)) _⟩
  left_inv x := by
    apply Subtype.ext
    funext t
    by_cases h : t = s
    · subst t
      exact Pi.single_eq_same _ _
    refine (Pi.single_eq_of_ne h _).trans ?_
    symm
    apply mem_koszulCochainsInt.mp x.property
    subst n
    rcases fin_one_cases s with rfl | rfl <;>
      rcases fin_one_cases t with rfl | rfl <;> simp_all
  right_inv m := Pi.single_eq_same _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oneOperatorCoord_apply {n : ℤ} (s : Finset (Fin 1)) (hs : (s.card : ℤ) = n)
    (x : (oneOperatorKoszul D).X n) : oneOperatorCoord D s hs x = x.val s := (rfl)

/-- The degree-zero coordinate. -/
abbrev oneOperatorZero : (oneOperatorKoszul D).X 0 ≃ₗ[R] M :=
  oneOperatorCoord D ∅ (by simp)

/-- The degree-one coordinate. -/
abbrev oneOperatorOne : (oneOperatorKoszul D).X 1 ≃ₗ[R] M :=
  oneOperatorCoord D {0} (by simp)

theorem oneOperatorOne_d (x : (oneOperatorKoszul D).X 0) :
    oneOperatorOne D ((oneOperatorKoszul D).d 0 1 x) = D (oneOperatorZero D x) := by
  change Subtype.val ((oneOperatorKoszul D).d 0 1 x) {0} = D (x.val ∅)
  erw [koszulCochainComplex_d_apply (fun _ : Fin 1 ↦ D) (fun _ _ _ ↦ Commute.refl D)
    (by decide : (0 : ℤ) + 1 = 1) x]
  simp [koszulCochainDifferential_apply, basisEraseSign_eq_neg_one_pow_card_filter_lt]

end TauCeti
