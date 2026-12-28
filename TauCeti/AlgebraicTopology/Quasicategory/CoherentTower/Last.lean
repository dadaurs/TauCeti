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
# Finite coherent sections and evaluation at the top

A family of sections of a finite inverse sequence can be extended along a monomorphism
once the value at the highest level has been extended. The lower levels and their coherent
comparisons are constructed by descending induction.
-/

public section

universe u

open CategoryTheory Limits MonoidalClosed MorphismProperty Simplicial

namespace SSet.SectionDiagram

open coherentIso

variable (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n)

/-- Evaluation at the last vertex of a finite string is a trivial fibration. -/
theorem rlp_ev_last [∀ n, Quasicategory (X n)] (n : ℕ) :
    (monomorphisms SSet.{u}).rlp ((segment X R n).ev (Fin.last n)) := by
  intro K L j (_ : Mono j)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let D := segment X R n
  let P (i : Fin (n + 1)) := { f : L ⟶ X i.val // j ≫ f = a ≫ D.ev i }
  let Paths (i : Fin n) (x : P i.succ) :=
    { p : L ⟶ (ihom coherentIso).obj (X i.val) //
      j ≫ p = a ≫ D.step i ∧ p ≫ evalAt x₁ _ = x.val ≫ R i.val }
  have h (i : Fin n) (x : P i.succ) : Nonempty (Paths i x) := by
    have := rlp_target (X i.val) j (monomorphisms.infer_property j)
    let f : K ⟶ (ihom coherentIso).obj (X i.val) := a ≫ D.step i
    have t : CommSq f j (evalAt x₁ (X i.val)) (x.val ≫ R i.val) := by
      constructor
      rw [← Category.assoc j, x.property]
      exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (D.step_target i)).trans
        (Category.assoc _ _ _).symm)
    exact ⟨⟨t.lift, t.fac_left, t.fac_right⟩⟩
  let p (i : Fin n) (x : P i.succ) := Classical.choice (h i x)
  let prev (i : Fin n) (x : P i.succ) : P i.castSucc :=
    ⟨(p i x).val ≫ evalAt x₀ _, by
      rw [← Category.assoc, (p i x).property.1]
      exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (D.step_source i))⟩
  let F : ∀ i, P i := Fin.reverseInduction (motive := P) ⟨b, sq.w.symm⟩ prev
  let G : D.Family L :=
    { obj := fun i ↦ (F i).val
      path := fun i ↦ (p i (F i.succ)).val
      source := by
        intro i
        have hx : F i.castSucc = prev i (F i.succ) := Fin.reverseInduction_castSucc i
        exact congrArg Subtype.val hx.symm
      target := fun i ↦ (p i (F i.succ)).property.2 }
  refine ⟨⟨{ l := G.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hom_ext
    · intro i
      rw [Category.assoc, Family.lift_ev]
      exact (F i).property
    · intro i
      rw [Category.assoc, Family.lift_step]
      exact (p i (F i.succ)).property.1
  · have hx : F (Fin.last n) = (⟨b, sq.w.symm⟩ : P (Fin.last n)) := Fin.reverseInduction_last
    exact (G.lift_ev (Fin.last n)).trans (congrArg Subtype.val hx)

/-- A finite coherent tower is categorically equivalent to its highest level. -/
theorem isCategoricalEquivalence_ev_last [∀ n, Quasicategory (X n)] (n : ℕ) :
    QCat.IsCategoricalEquivalence (ObjectProperty.homMk ((segment X R n).ev (Fin.last n)) :
      (⟨(segment X R n).sections, inferInstance⟩ : QCat.{u}) ⟶
        ⟨X n, inferInstance⟩) :=
  .of_rlp_monomorphisms (rlp_ev_last X R n)

end SSet.SectionDiagram
