/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.CategoryTheory.Category.Pointed.SegalAction
import Mathlib.Tactic.FinCases

/-!
# An algebra is the unit of its modules, in the homotopy category

Let `A` be a commutative algebra in a symmetric monoidal category `C`. The free `A`-module on the
unit object of `C` is `A`: the map `A ⊗ 1 ⟶ A` which extends the unit `1 ⟶ A` is an isomorphism. We
prove this for functors `a` on `Fin_*` with values in a category over `Fin_*`, where tensor products
are given by coCartesian lifts of the fold map `⟨2⟩ ⟶ ⟨1⟩`. It is applied to homotopy categories of
symmetric monoidal quasicategories.

## Main results

* `TauCeti.MarkedFinPointed.isIso_of_unit`: the map `A ⊗ 1 ⟶ A` is an isomorphism.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.4.1.5.
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti.MarkedFinPointed

variable {𝒳 : Type w} [Category.{v} 𝒳] {Q : 𝒳 ⥤ FinPointed.{u}}

/-- The inclusion of the first element of `⟨2⟩`. -/
@[expose]
def inclZero : FinPointed.mk.{u} 1 ⟶ .mk 2 := ⟨![0, 1], rfl⟩

/-- The map from `⟨1⟩` to the point. -/
@[expose]
def toPoint : FinPointed.mk.{u} 1 ⟶ .mk 0 := ⟨![0, 0], rfl⟩

/-- The map from the point to `⟨1⟩`. -/
@[expose]
def ofPoint : FinPointed.mk.{u} 0 ⟶ .mk 1 := ⟨![0], rfl⟩

lemma isInert_toPoint : toPoint.{u}.IsInert := by
  refine (FinPointed.Hom.isInert_iff _).2 ?_
  unfold ExistsUnique
  decide

lemma inclZero_projTwo_zero : inclZero.{u} ≫ projTwo 0 = 𝟙 _ := FinPointed.hom_ext (by decide)

lemma inclZero_projTwo_one : inclZero.{u} ≫ projTwo 1 = toPoint ≫ ofPoint :=
  FinPointed.hom_ext (by decide)

lemma inclZero_foldTwo : inclZero.{u} ≫ foldTwo = 𝟙 _ := FinPointed.hom_ext (by decide)

/-- **An algebra is the free module on the unit.** Let `a` be an algebra, and let `o` be the unit,
given with the map `b` to `a`. Let `P` be the pair of `a` and the unit, with projections `p`, and
let `κ : P ⟶ F` be its tensor product. If the composite of `κ` and `t : F ⟶ a` is the composite of
the map `w` with components the identity and `b`, and the multiplication of `a`, then `t` is an
isomorphism. The last hypothesis says that `P` is the image of `a` under the inclusion
`⟨1⟩ ⟶ ⟨2⟩`. -/
theorem isIso_of_unit (a : FinPointed.{u} ⥤ 𝒳)
    (ha : ∀ {m n : FinPointed.{u}} (f : m ⟶ n), Q.IsHomLift f (a.map f))
    (haS : IsSegalCone Q fun j ↦ a.map (projTwo j)) {P B F : 𝒳}
    (w : P ⟶ a.obj (.mk 2)) (hw : Q.IsHomLift (𝟙 (FinPointed.mk.{u} 2)) w)
    (p : ∀ j, P ⟶ ![a.obj (.mk 1), B] j) (hp : ∀ j, Q.IsHomLift (projTwo j) (p j))
    (hpS : IsSegalCone Q p)
    (o : a.obj (.mk 0) ⟶ B) (ho : Q.IsHomLift ofPoint o)
    (b : B ⟶ a.obj (.mk 1)) (hob : o ≫ b = a.map ofPoint)
    (hw₀ : w ≫ a.map (projTwo 0) = p 0) (hw₁ : w ≫ a.map (projTwo 1) = p 1 ≫ b)
    (κ : P ⟶ F) (hκ : Q.IsStronglyCocartesian foldTwo κ)
    (t : F ⟶ a.obj (.mk 1)) (ht : Q.IsHomLift (𝟙 (FinPointed.mk.{u} 1)) t)
    (hκt : κ ≫ t = w ≫ a.map foldTwo)
    (hP : ∀ j : a.obj (.mk 1) ⟶ P, Q.IsHomLift inclZero j → j ≫ p 0 = 𝟙 _ →
      j ≫ p 1 = a.map toPoint ≫ o → Q.IsStronglyCocartesian inclZero j) : IsIso t := by
  have := ha toPoint.{u}
  have ha₁ : Q.obj (a.obj (.mk 1)) = .mk 1 := IsHomLift.domain_eq Q toPoint (a.map toPoint)
  have hid : Q.IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (𝟙 (a.obj (.mk 1))) := IsHomLift.id ha₁
  let g : ∀ j, a.obj (.mk 1) ⟶ ![a.obj (.mk 1), B] j :=
    Fin.cons (𝟙 _) (Fin.cons (a.map toPoint ≫ o) (fun i ↦ i.elim0))
  have hg : ∀ j, Q.IsHomLift (inclZero ≫ projTwo j) (g j) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [inclZero_projTwo_zero]
      exact hid
    · rw [inclZero_projTwo_one]
      exact IsHomLift.comp Q toPoint ofPoint (a.map toPoint) o
  obtain ⟨j, hj, hjp⟩ := hpS.exists_isHomLift projTwo inclZero ha₁
    (IsHomLift.domain_eq Q (projTwo 0) (p 0)) g
  have hj₀ : j ≫ p 0 = 𝟙 _ := hjp 0
  have hj₁ : j ≫ p 1 = a.map toPoint ≫ o := hjp 1
  have hjc := hP j hj hj₀ hj₁
  have := ha (projTwo.{u} 0)
  have hjw : j ≫ w = a.map inclZero := by
    have := ha inclZero.{u}
    refine haS.hom_ext_of_isHomLift inclZero fun i ↦ ?_
    fin_cases i
    · refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hw₀).trans (hj₀.trans ?_))
      exact ((a.map_comp _ _).symm.trans ((congrArg a.map inclZero_projTwo_zero).trans
        (a.map_id _))).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hw₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hj₁).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hob).trans ?_)
      exact ((a.map_comp _ _).symm.trans (congrArg a.map inclZero_projTwo_one.symm)).trans
        (a.map_comp _ _)
  have h₁ : (j ≫ κ) ≫ t = 𝟙 _ := by
    rw [Category.assoc, hκt, reassoc_of% hjw, ← a.map_comp, inclZero_foldTwo, a.map_id]
  have hκ' : Q.IsHomLift foldTwo κ := hκ.toIsHomLift
  have hjκ : Q.IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (j ≫ κ) := by
    rw [← inclZero_foldTwo]
    infer_instance
  have h₂ : κ ≫ t ≫ j ≫ κ = κ ≫ 𝟙 _ := by
    refine Functor.IsStronglyCocartesian.ext Q inclZero j foldTwo ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (congrArg (j ≫ ·) (Category.comp_id κ).symm))
    simpa only [Category.assoc] using congrArg (· ≫ j ≫ κ) h₁
  have h₃ : t ≫ j ≫ κ = 𝟙 _ := by
    have : Q.IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (𝟙 F) :=
      IsHomLift.id (IsHomLift.codomain_eq Q foldTwo κ)
    exact Functor.IsStronglyCocartesian.ext Q foldTwo κ (𝟙 _) h₂
  exact ⟨j ≫ κ, h₃, h₁⟩

end TauCeti.MarkedFinPointed
