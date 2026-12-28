/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import TauCeti.CategoryTheory.TowerSection.RelativeLifting

/-!
# Functorial factorization by relative insertion

Factoring an arrow through its relative approximation at level `k` gives a relatively
inserted arrow followed by an arrow invertible at that level. Uniqueness of lifts makes
this factorization functorial, including when the source changes. This packages the
relative approximation in Scholze, *Geometry and Higher Category Theory*, Proposition 6.2
and Definition 6.5, for ordinary categorical towers.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

namespace MorphismProperty

variable {C : Type u} [Category.{v} C] {W V : MorphismProperty C}

/-- Given unique lifts between the two classes, any choice of factorization extends to
a functorial factorization. -/
def FunctorialFactorizationData.ofUniqueLifts (d : FactorizationData W V)
    (h : ∀ {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}, W i → V p →
      ∀ {f : A ⟶ X} {g : B ⟶ Y}, CommSq f i p g → ∃! l, i ≫ l = f ∧ l ≫ p = g) :
    FunctorialFactorizationData W V := by
  have u {f g : Arrow C} (φ : f ⟶ g) :
      ∃! l, (d f.hom).i ≫ l = φ.left ≫ (d g.hom).i ∧ l ≫ (d g.hom).p = (d f.hom).p ≫ φ.right :=
    h (d f.hom).hi (d g.hom).hp ⟨by
      rw [Category.assoc, (d g.hom).fac, φ.w, ← Category.assoc, (d f.hom).fac]⟩
  let m {f g : Arrow C} (φ : f ⟶ g) := (u φ).exists.choose
  have ml {f g : Arrow C} (φ : f ⟶ g) :
      (d f.hom).i ≫ m φ = φ.left ≫ (d g.hom).i := (u φ).exists.choose_spec.1
  have mr {f g : Arrow C} (φ : f ⟶ g) :
      m φ ≫ (d g.hom).p = (d f.hom).p ≫ φ.right := (u φ).exists.choose_spec.2
  exact {
    Z := {
      obj f := (d f.hom).Z
      map φ := m φ
      map_id f := (u (𝟙 f)).unique (u (𝟙 f)).exists.choose_spec (by simp)
      map_comp φ ψ := (u (φ ≫ ψ)).unique (u (φ ≫ ψ)).exists.choose_spec (by
        constructor
        · rw [← Category.assoc, ml, Category.assoc, ml, Arrow.comp_left, Category.assoc]
        · rw [Category.assoc, mr, ← Category.assoc, mr, Arrow.comp_right, Category.assoc]) }
    i := { app f := (d f.hom).i, naturality _ _ φ := (ml φ).symm }
    p := { app f := (d f.hom).p, naturality _ _ φ := mr φ }
    fac := NatTrans.ext (funext fun f ↦ (d f.hom).fac)
    hi f := (d f.hom).hi
    hp f := (d f.hom).hp }

end MorphismProperty

namespace TowerSection

open Limits MorphismProperty

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {L : ∀ n, C n ⥤ C (n + 1)} (adj : ∀ n, L n ⊣ R n)
  [∀ n, HasPushouts (C (n + 1))] [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (Y : C (n + 1)) (Z : Under ((R n).obj Y)),
    PreservesColimit (span ((L n).map Z.hom) ((adj n).counit.app Y)) (R n)]

/-- Factor through the relative counit. Its target arrow is inverted by evaluation at `k`. -/
def relativeFactorization (k : ℕ) {A B : TowerSection R} (f : A ⟶ B) :
    MapFactorizationData (relativeImage adj k)
      ((isomorphisms (C k)).inverseImage (evaluation R k)) f where
  Z := ((A.relativeInsertAt adj k).obj (Under.mk (f.app k))).right
  i := ((A.relativeInsertAt adj k).obj (Under.mk (f.app k))).hom
  p := ((A.relativeInsertAtAdjunction adj k).counit.app (Under.mk f)).right
  fac := Under.w ((A.relativeInsertAtAdjunction adj k).counit.app (Under.mk f))
  hi := (A.relativeInsertAt adj k).obj_mem_essImage _
  hp := by
    let M : Under ((evaluation R k).obj A) ⥤ Under A := A.relativeInsertAt adj k
    have : M.Full := (A.fullyFaithfulRelativeInsertAt adj k).full
    have : M.Faithful := (A.fullyFaithfulRelativeInsertAt adj k).faithful
    let a : M ⊣ Under.post (evaluation R k) := A.relativeInsertAtAdjunction adj k
    exact (Under.forget ((evaluation R k).obj A)).map_isIso
      ((Under.post (evaluation R k)).map (a.counit.app (Under.mk f)))

/-- Unique lifting supplies the action on commutative squares and proves functoriality. -/
def relativeFunctorialFactorization (k : ℕ) :
    FunctorialFactorizationData (relativeImage adj k)
      ((isomorphisms (C k)).inverseImage (evaluation R k)) :=
  .ofUniqueLifts (relativeFactorization adj k) (by
    intro A B X Y i p hi hp f g s
    have : IsIso (p.app k) := hp
    exact existsUnique_lift_of_relativeImage adj hi s)

instance (k : ℕ) : HasFunctorialFactorization (relativeImage adj k)
    ((isomorphisms (C k)).inverseImage (evaluation R k)) :=
  ⟨⟨relativeFunctorialFactorization adj k⟩⟩

instance (k : ℕ) : IsWeakFactorizationSystem (relativeImage adj k)
    ((isomorphisms (C k)).inverseImage (evaluation R k)) := by
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  rw [relativeImage_eq_llp] at hi
  exact hi p hp

end TowerSection

end CategoryTheory
