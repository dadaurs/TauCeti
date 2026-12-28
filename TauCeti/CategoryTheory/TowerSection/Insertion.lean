/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic

/-!
# Fully faithful insertion into a tower

If every transition admits a fully faithful left adjoint, repeatedly applying the left
adjoints extends any object of the initial stage to a section. Sending a map out of that
section to its component at zero is a bijection. This proves the insertion adjunction at
the level of ordinary categories. It is the categorical pattern of the module-category
embeddings in Scholze, *Geometry and Higher Category Theory*, Remark 3.14.
-/

@[expose] public section

universe v u

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]

variable (L) in
/-- Iterating the forward functors from level zero. -/
def iterate (A : C 0) : ∀ n, C n
  | 0 => A
  | n + 1 => (L n).obj (iterate A n)

/-- Repeated insertion gives a section, with structure maps the adjunction units. -/
noncomputable def insertObj (A : C 0) : TowerSection R where
  obj := iterate L A
  step n := (asIso (adj n).unit).app (iterate L A n)

variable {A : C 0} {X : TowerSection R}

/-- The successive components of a map out of an inserted object are mates. -/
def extendApp (f : A ⟶ X.obj 0) : ∀ n, iterate L A n ⟶ X.obj n
  | 0 => f
  | n + 1 => ((adj n).homEquiv _ _).symm (extendApp f n ≫ (X.step n).hom)

/-- Extend a map at level zero up the entire tower. -/
noncomputable def extend (f : A ⟶ X.obj 0) : insertObj adj A ⟶ X where
  app := extendApp adj f
  comm n := by
    exact ((adj n).homEquiv (iterate L A n) (X.obj (n + 1))).apply_symm_apply
      (extendApp adj f n ≫ (X.step n).hom)

@[simp]
lemma extend_app_zero (f : A ⟶ X.obj 0) : (extend adj f).app 0 = f := rfl

/-- The level-zero component determines any map out of an inserted object. -/
lemma insert_hom_ext {f g : insertObj adj A ⟶ X} (h : f.app 0 = g.app 0) : f = g := by
  apply hom_ext
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ((adj n).homEquiv (iterate L A n) (X.obj (n + 1))).injective
    exact (f.comm n).trans ((congrArg (· ≫ (X.step n).hom) ih).trans (g.comm n).symm)

/-- The universal property of repeated insertion. -/
noncomputable def insertHomEquiv (A : C 0) (X : TowerSection R) :
    (insertObj adj A ⟶ X) ≃ (A ⟶ X.obj 0) where
  toFun f := f.app 0
  invFun f := extend adj f
  left_inv _ := insert_hom_ext adj rfl
  right_inv _ := rfl

/-- Insertion at level zero. -/
noncomputable def insertion : C 0 ⥤ TowerSection R :=
  Adjunction.leftAdjointOfEquiv (G := evaluation R 0) (insertHomEquiv adj)
    (fun _ _ _ _ _ ↦ rfl)

/-- Insertion is left adjoint to evaluation at level zero. -/
noncomputable def insertionAdjunction : insertion adj ⊣ evaluation R 0 :=
  Adjunction.adjunctionOfEquivLeft (G := evaluation R 0) (insertHomEquiv adj)
    (fun _ _ _ _ _ ↦ rfl)

@[simp]
lemma insertionAdjunction_unit_app (A : C 0) :
    (insertionAdjunction adj).unit.app A = 𝟙 A := rfl

instance : IsIso (insertionAdjunction adj).unit := by
  have : ∀ A, IsIso ((insertionAdjunction adj).unit.app A) := fun A ↦ by
    rw [insertionAdjunction_unit_app]
    exact ⟨𝟙 A, Category.id_comp _, Category.id_comp _⟩
  exact NatIso.isIso_of_isIso_app _

/-- Each initial-stage object embeds fully faithfully via its iterated images. -/
noncomputable def fullyFaithfulInsertion : (insertion adj).FullyFaithful :=
  (insertionAdjunction adj).fullyFaithfulLOfIsIsoUnit

end CategoryTheory.TowerSection
