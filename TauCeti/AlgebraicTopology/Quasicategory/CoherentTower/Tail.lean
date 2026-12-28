/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.PathFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Sequence

/-!
# Restriction to tails of a coherent tower

Forgetting a finite initial segment is a trivial fibration. For one step, the lifting
problem only asks us to extend a coherent comparison with prescribed target.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalClosed MorphismProperty Simplicial

namespace SSet.SectionDiagram

open coherentIso

variable (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n)

/-- The inverse sequence starting in degree one. -/
abbrev tail := omega (fun n ↦ X (n + 1)) (fun n ↦ R (n + 1))

/-- Forget the first component of a tower. -/
noncomputable def drop : (omega X R).sections ⟶ (tail X R).sections :=
  Family.lift
    { obj := fun n ↦ (omega X R).ev (n + 1)
      path := fun n ↦ (omega X R).step (n + 1)
      source := fun n ↦ (omega X R).step_source (n + 1)
      target := fun n ↦ (omega X R).step_target (n + 1) }

@[reassoc (attr := simp)]
lemma drop_ev (n : ℕ) :
    drop X R ≫ (tail X R).ev n = (omega X R).ev (n + 1) :=
  Family.lift_ev _ n

@[reassoc (attr := simp)]
lemma drop_step (n : ℕ) :
    drop X R ≫ (tail X R).step n = (omega X R).step (n + 1) :=
  Family.lift_step _ n

variable {X R} {K : SSet.{u}}

/-- Prepend an arbitrary coherent comparison ending at the prescribed restriction. -/
noncomputable def prepend (b : K ⟶ (tail X R).sections)
    (p : K ⟶ (ihom coherentIso).obj (X 0))
    (h : p ≫ evalAt x₁ _ = b ≫ (tail X R).ev 0 ≫ R 0) : K ⟶ (omega X R).sections :=
  Family.lift
    { obj := fun i ↦ Nat.casesOn (motive := fun n ↦ K ⟶ X n) i (p ≫ evalAt x₀ _)
        (fun n ↦ b ≫ (tail X R).ev n)
      path := fun i ↦ Nat.casesOn (motive := fun n ↦ K ⟶ (ihom coherentIso).obj (X n)) i p
        (fun n ↦ b ≫ (tail X R).step n)
      source := by
        rintro (_ | n)
        · rfl
        · exact (Category.assoc _ _ _).trans
            (congrArg (b ≫ ·) ((tail X R).step_source n))
      target := by
        rintro (_ | n)
        · exact h.trans (Category.assoc _ _ _).symm
        · exact (Category.assoc _ _ _).trans
            ((congrArg (b ≫ ·) ((tail X R).step_target n)).trans
              (Category.assoc _ _ _).symm) }

variable (X R)

/-- Deleting the first component of a tower only forgets a contractible choice. -/
theorem rlp_drop_one [Quasicategory (X 0)] :
    (monomorphisms SSet.{u}).rlp (drop X R) := by
  intro K L j (_ : Mono j)
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := rlp_target (X 0) j (monomorphisms.infer_property j)
  let p : K ⟶ (ihom coherentIso).obj (X 0) := a ≫ (omega X R).step 0
  have t : CommSq p j (evalAt x₁ (X 0))
      (b ≫ (tail X R).ev 0 ≫ R 0) := by
    constructor
    rw [← Category.assoc j, ← sq.w, Category.assoc a]
    refine Eq.trans ?_ (congrArg (a ≫ ·) (drop_ev_assoc X R 0 (R 0))).symm
    exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((omega X R).step_target 0))
  refine ⟨⟨{ l := prepend b t.lift t.fac_right, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hom_ext
    · rintro (_ | n)
      · rw [Category.assoc, prepend, Family.lift_ev]
        exact (t.fac_left_assoc _).trans ((Category.assoc _ _ _).trans
          (congrArg (a ≫ ·) ((omega X R).step_source 0)))
      · rw [Category.assoc, prepend, Family.lift_ev]
        exact (sq.w_assoc _).symm.trans (congrArg (a ≫ ·) (drop_ev X R n))
    · rintro (_ | n)
      · rw [Category.assoc, prepend, Family.lift_step]
        exact t.fac_left
      · rw [Category.assoc, prepend, Family.lift_step]
        exact (sq.w_assoc _).symm.trans (congrArg (a ≫ ·) (drop_step X R n))
  · apply hom_ext
    · intro n
      rw [Category.assoc, drop_ev]
      exact Family.lift_ev _ (n + 1)
    · intro n
      rw [Category.assoc, drop_step]
      exact Family.lift_step _ (n + 1)

/-- Restriction to the tail is a categorical equivalence of quasicategories. -/
theorem isCategoricalEquivalence_drop [∀ n, Quasicategory (X n)] :
    QCat.IsCategoricalEquivalence (ObjectProperty.homMk (drop X R) :
      (⟨(omega X R).sections, inferInstance⟩ : QCat.{u}) ⟶
        ⟨(tail X R).sections, omega_quasicategory _ _⟩) :=
  .of_rlp_monomorphisms (rlp_drop_one X R)

end SSet.SectionDiagram
