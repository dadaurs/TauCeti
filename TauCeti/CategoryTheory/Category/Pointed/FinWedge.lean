/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.CategoryTheory.Category.Pointed.Fin
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Products.Basic

/-!
# The wedge sum of finite pointed sets

We define the wedge sum `⟨m⟩ ∨ ⟨n⟩ = ⟨m + n⟩` as a functor `Fin_* × Fin_* ⥤ Fin_*`, and show that it
is left adjoint to the diagonal: the wedge sum is the coproduct of pointed sets. The counit of the
adjunction is the fold map `⟨n⟩ ∨ ⟨n⟩ ⟶ ⟨n⟩`.

The summands are ordered lexicographically, so that `⟨n⟩ ∨ ⟨0⟩` is `⟨n⟩` on the nose.

## Main definitions

* `TauCeti.FinPointed.wedge`: the wedge sum functor.
* `TauCeti.FinPointed.wedgeAdjunction`: the adjunction between the wedge sum and the diagonal.

## Main results

* `TauCeti.FinPointed.Hom.IsInert.wedge_map`: the wedge sum of two inert maps is inert.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.4.7.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.FinPointed

variable {m n m' n' k : FinPointed.{u}}

/-- The inclusion of the first summand of the wedge sum. -/
@[expose]
def wedgeInl (m n : FinPointed.{u}) : m ⟶ mk (m.len + n.len) where
  toFun := Fin.cases 0 fun i ↦ (Fin.castAdd n.len i).succ
  map_zero := rfl

/-- The inclusion of the second summand of the wedge sum. -/
@[expose]
def wedgeInr (m n : FinPointed.{u}) : n ⟶ mk (m.len + n.len) where
  toFun := Fin.cases 0 fun i ↦ (Fin.natAdd m.len i).succ
  map_zero := rfl

/-- The map out of the wedge sum with given restrictions to the summands. -/
@[expose]
def wedgeDesc (f : m ⟶ k) (g : n ⟶ k) : mk (m.len + n.len) ⟶ k where
  toFun := Fin.cases 0 (Fin.addCases (fun i ↦ f.toFun i.succ) fun j ↦ g.toFun j.succ)
  map_zero := rfl

lemma wedgeInl_toFun_succ (i : Fin m.len) :
    (wedgeInl m n).toFun i.succ = (Fin.castAdd n.len i).succ := (rfl)

lemma wedgeInr_toFun_succ (i : Fin n.len) :
    (wedgeInr m n).toFun i.succ = (Fin.natAdd m.len i).succ := (rfl)

lemma wedgeDesc_toFun_castAdd (f : m ⟶ k) (g : n ⟶ k) (i : Fin m.len) :
    (wedgeDesc f g).toFun (Fin.castAdd n.len i).succ = f.toFun i.succ :=
  Fin.addCases_left (motive := fun _ ↦ Fin (k.len + 1)) (left := fun i ↦ f.toFun i.succ)
    (right := fun i ↦ g.toFun i.succ) i

lemma wedgeDesc_toFun_natAdd (f : m ⟶ k) (g : n ⟶ k) (i : Fin n.len) :
    (wedgeDesc f g).toFun (Fin.natAdd m.len i).succ = g.toFun i.succ :=
  Fin.addCases_right (motive := fun _ ↦ Fin (k.len + 1)) (left := fun i ↦ f.toFun i.succ)
    (right := fun i ↦ g.toFun i.succ) i

@[reassoc (attr := simp)]
lemma wedgeInl_desc (f : m ⟶ k) (g : n ⟶ k) : wedgeInl m n ≫ wedgeDesc f g = f := by
  refine hom_ext fun i ↦ ?_
  induction i using Fin.cases with
  | zero => exact (Hom.map_zero _).trans f.map_zero.symm
  | succ i => exact wedgeDesc_toFun_castAdd f g i

@[reassoc (attr := simp)]
lemma wedgeInr_desc (f : m ⟶ k) (g : n ⟶ k) : wedgeInr m n ≫ wedgeDesc f g = g := by
  refine hom_ext fun i ↦ ?_
  induction i using Fin.cases with
  | zero => exact (Hom.map_zero _).trans g.map_zero.symm
  | succ i => exact wedgeDesc_toFun_natAdd f g i

/-- A map out of the wedge sum is determined by its restrictions to the summands. -/
lemma wedge_hom_ext {f g : mk (m.len + n.len) ⟶ k} (h₁ : wedgeInl m n ≫ f = wedgeInl m n ≫ g)
    (h₂ : wedgeInr m n ≫ f = wedgeInr m n ≫ g) : f = g := by
  refine hom_ext fun i ↦ ?_
  induction i using Fin.cases with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | succ i =>
    induction i using Fin.addCases with
    | left i => exact congrArg (fun k ↦ Hom.toFun k i.succ) h₁
    | right i => exact congrArg (fun k ↦ Hom.toFun k i.succ) h₂

/-- **The wedge sum** `Fin_* × Fin_* ⥤ Fin_*`, with `⟨m⟩ ∨ ⟨n⟩ = ⟨m + n⟩`. -/
@[expose, simps obj]
def wedge : FinPointed.{u} × FinPointed.{u} ⥤ FinPointed.{u} where
  obj x := mk (x.1.len + x.2.len)
  map {x y} f := wedgeDesc (f.1 ≫ wedgeInl y.1 y.2) (f.2 ≫ wedgeInr y.1 y.2)
  map_id x := wedge_hom_ext (by simp) (by simp)
  map_comp f g := wedge_hom_ext (by simp) (by simp)

@[reassoc, simp]
lemma wedgeInl_wedge_map {x y : FinPointed.{u} × FinPointed.{u}} (f : x ⟶ y) :
    wedgeInl x.1 x.2 ≫ wedge.map f = f.1 ≫ wedgeInl y.1 y.2 :=
  wedgeInl_desc _ _

@[reassoc, simp]
lemma wedgeInr_wedge_map {x y : FinPointed.{u} × FinPointed.{u}} (f : x ⟶ y) :
    wedgeInr x.1 x.2 ≫ wedge.map f = f.2 ≫ wedgeInr y.1 y.2 :=
  wedgeInr_desc _ _

/-- **The wedge sum is the coproduct of finite pointed sets**: it is left adjoint to the diagonal.
-/
def wedgeAdjunction : wedge.{u} ⊣ Functor.diag FinPointed.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv x k :=
        { toFun f := (wedgeInl x.1 x.2 ≫ f, wedgeInr x.1 x.2 ≫ f)
          invFun g := wedgeDesc g.1 g.2
          left_inv f := wedge_hom_ext (by simp) (by simp)
          right_inv g := Prod.ext (by simp) (by simp) }
      homEquiv_naturality_left_symm {x y k} f g := by
        change wedgeDesc (f.1 ≫ g.1) (f.2 ≫ g.2) = wedge.map f ≫ wedgeDesc g.1 g.2
        refine wedge_hom_ext ((wedgeInl_desc _ _).trans ?_) ((wedgeInr_desc _ _).trans ?_)
        · exact ((wedgeInl_wedge_map_assoc f _).trans ((Category.assoc _ _ _).trans
            (congrArg (f.1 ≫ ·) (wedgeInl_desc _ _)))).symm
        · exact ((wedgeInr_wedge_map_assoc f _).trans ((Category.assoc _ _ _).trans
            (congrArg (f.2 ≫ ·) (wedgeInr_desc _ _)))).symm
      homEquiv_naturality_right f g :=
        Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm }

lemma wedgeAdjunction_unit_app (x : FinPointed.{u} × FinPointed.{u}) :
    wedgeAdjunction.unit.app x = (wedgeInl x.1 x.2, wedgeInr x.1 x.2) := by
  rw [wedgeAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  exact Prod.ext (Category.comp_id _) (Category.comp_id _)

lemma wedgeAdjunction_counit_app (n : FinPointed.{u}) :
    wedgeAdjunction.counit.app n = wedgeDesc (𝟙 n) (𝟙 n) := by
  rw [wedgeAdjunction, Adjunction.mkOfHomEquiv_counit_app]
  rfl

lemma val_wedgeInl_toFun (i : Fin (m.len + 1)) : ((wedgeInl m n).toFun i).val = i.val := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

lemma val_wedgeInr_toFun_succ (i : Fin n.len) :
    ((wedgeInr m n).toFun i.succ).val = m.len + i.val + 1 := (rfl)

/-- Every element of the wedge sum lies in one of the summands. -/
lemma exists_wedgeInl_or_wedgeInr (x : Fin (m.len + n.len + 1)) :
    (∃ i, (wedgeInl m n).toFun i = x) ∨ ∃ i, (wedgeInr m n).toFun i = x := by
  induction x using Fin.cases with
  | zero => exact .inl ⟨0, rfl⟩
  | succ i =>
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i.succ, rfl⟩
    | right i => exact .inr ⟨i.succ, rfl⟩

lemma wedgeInl_injective (m n : FinPointed.{u}) : Function.Injective (wedgeInl m n).toFun :=
  Function.LeftInverse.injective (g := (wedgeDesc (𝟙 m) ⟨fun _ ↦ 0, rfl⟩).toFun) fun i ↦
    congrArg (fun k ↦ Hom.toFun k i) (wedgeInl_desc (𝟙 m) (⟨fun _ ↦ 0, rfl⟩ : n ⟶ m))

lemma wedgeInr_injective (m n : FinPointed.{u}) : Function.Injective (wedgeInr m n).toFun :=
  Function.LeftInverse.injective (g := (wedgeDesc ⟨fun _ ↦ 0, rfl⟩ (𝟙 n)).toFun) fun i ↦
    congrArg (fun k ↦ Hom.toFun k i) (wedgeInr_desc (⟨fun _ ↦ 0, rfl⟩ : m ⟶ n) (𝟙 n))

/-- The two summands intersect in the basepoint. -/
lemma eq_zero_of_wedgeInl_eq_wedgeInr {i : Fin (m.len + 1)} {j : Fin (n.len + 1)}
    (h : (wedgeInl m n).toFun i = (wedgeInr m n).toFun j) : (wedgeInl m n).toFun i = 0 := by
  have h₁ : i = 0 := (congrArg (fun k ↦ Hom.toFun k i)
      (wedgeInl_desc (𝟙 m) (⟨fun _ ↦ 0, rfl⟩ : n ⟶ m))).symm.trans
    ((congrArg (wedgeDesc (𝟙 m) (⟨fun _ ↦ 0, rfl⟩ : n ⟶ m)).toFun h).trans
      (congrArg (fun k ↦ Hom.toFun k j) (wedgeInr_desc (𝟙 m) (⟨fun _ ↦ 0, rfl⟩ : n ⟶ m))))
  rw [h₁, Hom.map_zero]

/-- The wedge sum of two inert maps is inert. -/
lemma Hom.IsInert.wedge_map {x y : FinPointed.{u} × FinPointed.{u}} {f : x ⟶ y}
    (h₁ : f.1.IsInert) (h₂ : f.2.IsInert) : (wedge.map f).IsInert := by
  have hl (i) : (wedge.map f).toFun ((wedgeInl x.1 x.2).toFun i) =
      (wedgeInl y.1 y.2).toFun (f.1.toFun i) :=
    congrArg (fun k ↦ Hom.toFun k i) (wedgeInl_wedge_map f)
  have hr (i) : (wedge.map f).toFun ((wedgeInr x.1 x.2).toFun i) =
      (wedgeInr y.1 y.2).toFun (f.2.toFun i) :=
    congrArg (fun k ↦ Hom.toFun k i) (wedgeInr_wedge_map f)
  rw [Hom.isInert_iff]
  intro j hj
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_wedgeInl_or_wedgeInr j
  · obtain ⟨i, rfl, hi⟩ := h₁.existsUnique
      (show j ≠ 0 by rintro rfl; exact hj (Hom.map_zero _))
    refine ⟨_, hl i, fun z hz ↦ ?_⟩
    obtain ⟨i', rfl⟩ | ⟨i', rfl⟩ := exists_wedgeInl_or_wedgeInr z
    · rw [hi i' (wedgeInl_injective _ _ ((hl i').symm.trans hz))]
    · exact absurd (eq_zero_of_wedgeInl_eq_wedgeInr (hz.symm.trans (hr i'))) hj
  · obtain ⟨i, rfl, hi⟩ := h₂.existsUnique
      (show j ≠ 0 by rintro rfl; exact hj (Hom.map_zero _))
    refine ⟨_, hr i, fun z hz ↦ ?_⟩
    obtain ⟨i', rfl⟩ | ⟨i', rfl⟩ := exists_wedgeInl_or_wedgeInr z
    · have h := (hl i').symm.trans hz
      exact absurd (h.symm.trans (eq_zero_of_wedgeInl_eq_wedgeInr h)) hj
    · rw [hi i' (wedgeInr_injective _ _ ((hr i').symm.trans hz))]

end TauCeti.FinPointed
