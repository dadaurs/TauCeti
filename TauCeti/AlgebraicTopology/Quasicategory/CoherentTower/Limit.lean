/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Sequence

/-!
# Recovering a coherent tower from its finite segments

The simplicial set of coherent sections of an inverse sequence is the limit in simplicial
sets of the finite segments under restriction. The proof recovers each component at the
first stage where it is defined. This is a strict limit statement in simplicial sets.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Simplicial

namespace SSet.SectionDiagram

variable (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n)

/-- The inverse system of finite segments under restriction. -/
noncomputable abbrev segments : ℕᵒᵖ ⥤ SSet.{u} where
  obj n := (segment X R n.unop).sections
  map f := restrict X R (leOfHom f.unop)
  map_id n := restrict_refl X R n.unop
  map_comp f g := (restrict_comp X R (leOfHom f.unop) (leOfHom g.unop)).symm

/-- The cone defined by forgetting all sufficiently high levels. -/
noncomputable abbrev truncationCone : Cone (segments X R) where
  pt := (omega X R).sections
  π :=
    { app := fun n ↦ truncate X R n.unop
      naturality := fun _ _ f ↦ (Category.id_comp _).trans
        (truncate_restrict X R (leOfHom f.unop)).symm }

variable {X R} (s : Cone (segments X R))

@[reassoc]
lemma cone_restrict {n m : ℕ} (h : m ≤ n) :
    s.π.app (op n) ≫ restrict X R h = s.π.app (op m) :=
  s.w (homOfLE h).op

lemma cone_ev {n : ℕ} (i : Fin (n + 1)) :
    s.π.app (op n) ≫ (segment X R n).ev i =
      s.π.app (op i.val) ≫ (segment X R i.val).ev (Fin.last i.val) := by
  have h : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [← cone_restrict s h, Category.assoc, restrict_ev]
  rfl

lemma cone_step {n : ℕ} (i : Fin n) :
    s.π.app (op n) ≫ (segment X R n).step i =
      s.π.app (op (i.val + 1)) ≫ (segment X R (i.val + 1)).step (Fin.last i.val) := by
  have h : i.val + 1 ≤ n := i.isLt
  rw [← cone_restrict s h, Category.assoc, restrict_step]
  rfl

/-- Assemble a compatible sequence of finite sections. -/
noncomputable def assemble : s.pt ⟶ (omega X R).sections :=
  Family.lift
    { obj := fun i ↦ s.π.app (op i) ≫ (segment X R i).ev (Fin.last i)
      path := fun i ↦ s.π.app (op (i + 1)) ≫ (segment X R (i + 1)).step (Fin.last i)
      source := fun i ↦ by
        refine (Category.assoc _ _ _).trans ((congrArg (s.π.app (op (i + 1)) ≫ ·)
          ((segment X R (i + 1)).step_source (Fin.last i))).trans ?_)
        exact cone_ev s (Fin.last i).castSucc
      target := fun i ↦ by
        refine (Category.assoc _ _ _).trans ((congrArg (s.π.app (op (i + 1)) ≫ ·)
          ((segment X R (i + 1)).step_target (Fin.last i))).trans ?_)
        exact (Category.assoc _ _ _).symm }

@[reassoc (attr := simp)]
lemma assemble_truncate (n : ℕ) :
    assemble s ≫ truncate X R n = s.π.app (op n) := by
  apply hom_ext
  · intro i
    rw [Category.assoc, truncate_ev]
    refine (Family.lift_ev _ i.val).trans ?_
    exact (cone_ev s i).symm
  · intro i
    rw [Category.assoc, truncate_step]
    refine (Family.lift_step _ i.val).trans ?_
    exact (cone_step s i).symm

/-- The infinite tower is the limit of the tower of its finite truncations. -/
noncomputable def truncationIsLimit (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n) :
    IsLimit (truncationCone X R) where
  lift := assemble
  fac s i := assemble_truncate s i.unop
  uniq s f h := by
    change (s.pt ⟶ (omega X R).sections) at f
    have h' (n : ℕ) : f ≫ truncate X R n = s.π.app (op n) := h (op n)
    apply hom_ext
    · intro i
      have a := congrArg (· ≫ (segment X R i).ev (Fin.last i)) (h' i)
      rw [Category.assoc, truncate_ev] at a
      refine a.trans ?_
      unfold assemble
      symm
      exact Family.lift_ev _ i
    · intro i
      have a := congrArg (· ≫ (segment X R (i + 1)).step (Fin.last i)) (h' (i + 1))
      rw [Category.assoc, truncate_step] at a
      refine a.trans ?_
      unfold assemble
      symm
      exact Family.lift_step _ i

end SSet.SectionDiagram
