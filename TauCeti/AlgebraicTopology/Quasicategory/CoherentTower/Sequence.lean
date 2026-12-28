/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Basic

/-!
# Inverse sequences and finite truncations

The inverse sequence associated to restriction maps between successive simplicial sets,
and the maps forgetting all levels above a finite cutoff. The restriction identities
hold for the comparisons as well as the objects.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial

namespace SSet.SectionDiagram

variable (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n)

/-- The graph of a countably infinite inverse sequence. -/
def omega : SectionDiagram.{u} ℕ ℕ where
  src := Nat.succ
  tgt := id
  obj := X
  map := R

/-- Restrict the inverse sequence to the levels from zero through `n`. -/
def segment (n : ℕ) : SectionDiagram.{u} (Fin (n + 1)) (Fin n) where
  src := Fin.succ
  tgt := Fin.castSucc
  obj i := X i.val
  map i := R i.val

instance omega_quasicategory [∀ n, Quasicategory (X n)] :
    Quasicategory (omega X R).sections := by
  have : ∀ i, Quasicategory ((omega X R).obj i) := fun i ↦ inferInstanceAs (Quasicategory (X i))
  infer_instance

instance segment_quasicategory [∀ n, Quasicategory (X n)] (n : ℕ) :
    Quasicategory (segment X R n).sections := by
  have : ∀ i, Quasicategory ((segment X R n).obj i) :=
    fun i ↦ inferInstanceAs (Quasicategory (X i.val))
  infer_instance

/-- Keep precisely the levels through `n` and the first `n` comparisons. -/
noncomputable def truncate (n : ℕ) : (omega X R).sections ⟶ (segment X R n).sections :=
  Family.lift
    { obj := fun i ↦ (omega X R).ev i.val
      path := fun i ↦ (omega X R).step i.val
      source := fun i ↦ (omega X R).step_source i.val
      target := fun i ↦ (omega X R).step_target i.val }

@[reassoc (attr := simp)]
lemma truncate_ev (n : ℕ) (i : Fin (n + 1)) :
    truncate X R n ≫ (segment X R n).ev i = (omega X R).ev i.val :=
  Family.lift_ev _ _

@[reassoc (attr := simp)]
lemma truncate_step (n : ℕ) (i : Fin n) :
    truncate X R n ≫ (segment X R n).step i = (omega X R).step i.val :=
  Family.lift_step _ _

/-- Restriction along an inclusion of finite initial segments. -/
noncomputable def restrict {m n : ℕ} (h : m ≤ n) :
    (segment X R n).sections ⟶ (segment X R m).sections :=
  Family.lift
    { obj := fun i ↦ (segment X R n).ev (i.castLE (Nat.succ_le_succ h))
      path := fun i ↦ (segment X R n).step (i.castLE h)
      source := fun i ↦ (segment X R n).step_source (i.castLE h)
      target := fun i ↦ (segment X R n).step_target (i.castLE h) }

@[reassoc (attr := simp)]
lemma restrict_ev {m n : ℕ} (h : m ≤ n) (i : Fin (m + 1)) :
    restrict X R h ≫ (segment X R m).ev i =
      (segment X R n).ev (i.castLE (Nat.succ_le_succ h)) :=
  Family.lift_ev _ _

@[reassoc (attr := simp)]
lemma restrict_step {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    restrict X R h ≫ (segment X R m).step i = (segment X R n).step (i.castLE h) :=
  Family.lift_step _ _

@[simp]
lemma restrict_refl (n : ℕ) : restrict X R (le_refl n) = 𝟙 _ := by
  apply hom_ext <;> intro i <;> simp

@[reassoc (attr := simp)]
lemma restrict_comp {l m n : ℕ} (h : m ≤ n) (k : l ≤ m) :
    restrict X R h ≫ restrict X R k = restrict X R (k.trans h) := by
  apply hom_ext
  · intro i
    simp only [Category.assoc, restrict_ev]
    exact restrict_ev X R h (i.castLE (Nat.succ_le_succ k))
  · intro i
    simp only [Category.assoc, restrict_step]
    exact restrict_step X R h (i.castLE k)

@[reassoc (attr := simp)]
lemma truncate_restrict {m n : ℕ} (h : m ≤ n) :
    truncate X R n ≫ restrict X R h = truncate X R m := by
  apply hom_ext
  · intro i
    simp only [Category.assoc, restrict_ev, truncate_ev]
    exact truncate_ev X R n (i.castLE (Nat.succ_le_succ h))
  · intro i
    simp only [Category.assoc, restrict_step, truncate_step]
    exact truncate_step X R n (i.castLE h)

end SSet.SectionDiagram
