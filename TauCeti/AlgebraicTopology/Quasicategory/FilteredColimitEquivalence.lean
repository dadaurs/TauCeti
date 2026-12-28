/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Equivalences in filtered colimits of simplicial sets

An edge in a filtered diagram of simplicial sets that becomes an equivalence in the colimit is an
equivalence at a later stage of the diagram.

## Main results

* `SSet.Edge.exists_isEquivalence_of_isColimit`.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet.Edge

private lemma isEquivalence_mk'_iff_exists {X : SSet.{u}} (s : X _⦋1⦌) :
    (mk' s).IsEquivalence ↔ ∃ a b : X _⦋2⦌, X.δ 2 a = s ∧ X.δ 0 b = s ∧ X.δ 0 a = X.δ 2 b ∧
      X.δ 1 a = X.σ 0 (X.δ 1 s) ∧ X.δ 1 b = X.σ 0 (X.δ 0 s) := by
  constructor
  · intro h
    have I := h.invStruct
    exact ⟨I.homInvId.simplex, I.invHomId.simplex, I.homInvId.d₂, I.invHomId.d₀,
      I.homInvId.d₀.trans I.invHomId.d₂.symm, I.homInvId.d₁, I.invHomId.d₁⟩
  · rintro ⟨a, b, h₁, h₂, h₃, h₄, h₅⟩
    have h : X.δ 1 (X.δ 0 a) = X.δ 0 s := by
      rw [← h₁]
      exact (ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)) a).symm
    have h' : X.δ 0 (X.δ 0 a) = X.δ 1 s := by
      refine (ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl)
        a).symm.trans ?_
      refine (congrArg (X.δ 0) h₄).trans ?_
      exact ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) _
    let I : (mk' s).InvStruct :=
      { inv := .mk (X.δ 0 a) h h'
        homInvId := .mk a h₁ rfl h₄
        invHomId := .mk b h₃.symm h₂ h₅ }
    exact I.isEquivalence

variable {J : Type w} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{max w u}} {c : Cocone F}

/-- **Equivalences in filtered colimits.** An edge in a filtered diagram of simplicial sets that
becomes an equivalence in the colimit is an equivalence at a later stage. -/
theorem exists_isEquivalence_of_isColimit (hc : IsColimit c) {j : J} (s : (F.obj j) _⦋1⦌)
    (hs : (mk' ((c.ι.app j).app _ s)).IsEquivalence) :
    ∃ (k : J) (f : j ⟶ k), (mk' ((F.map f).app _ s)).IsEquivalence := by
  have hc' (n) := isColimitOfPreserves ((evaluation _ _).obj n) hc
  have heq {n} {i : J} (x y : (F.obj i).obj n) (h : (c.ι.app i).app n x = (c.ι.app i).app n y) :
      ∃ (k : J) (f : i ⟶ k), (F.map f).app n x = (F.map f).app n y :=
    (Types.FilteredColimit.isColimit_eq_iff' (hc' n) x y).1 h
  have hmap {n} {i k : J} (f : i ⟶ k) (x : (F.obj i).obj n) :
      (c.ι.app k).app n ((F.map f).app n x) = (c.ι.app i).app n x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) n) x
  have hcomp {n} {i k l : J} (f : i ⟶ k) (g : k ⟶ l) (x : (F.obj i).obj n) :
      (F.map g).app n ((F.map f).app n x) = (F.map (f ≫ g)).app n x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) n) x).symm
  obtain ⟨a, b, h₁, h₂, h₃, h₄, h₅⟩ := (isEquivalence_mk'_iff_exists _).1 hs
  -- The two triangles come from a common stage `i` of the diagram.
  obtain ⟨i, f, a, b, rfl, rfl⟩ : ∃ (i : J) (_ : j ⟶ i) (a' b' : (F.obj i) _⦋2⦌),
      (c.ι.app i).app _ a' = a ∧ (c.ι.app i).app _ b' = b := by
    obtain ⟨i₁, a, rfl⟩ := Types.jointly_surjective_of_isColimit (hc' _) a
    obtain ⟨i₂, b, rfl⟩ := Types.jointly_surjective_of_isColimit (hc' _) b
    exact ⟨_, IsFiltered.firstToMax₃ j i₁ i₂, (F.map (IsFiltered.secondToMax₃ j i₁ i₂)).app _ a,
      (F.map (IsFiltered.thirdToMax₃ j i₁ i₂)).app _ b, hmap _ _, hmap _ _⟩
  -- Every equation between simplices holds at a later stage.
  have key {n} (x y : (F.obj i).obj n) (h : (c.ι.app i).app n x = (c.ι.app i).app n y)
      {i' : J} (g : i ⟶ i') : ∃ (k : J) (t : i ⟶ k) (_ : ∃ g', g ≫ g' = t), ∀ ⦃l⦄ (t' : i ⟶ l),
        (∃ g', t ≫ g' = t') → (F.map t').app n x = (F.map t').app n y := by
    obtain ⟨k, t, ht⟩ := heq ((F.map g).app n x) ((F.map g).app n y) (by rw [hmap, hmap, h])
    refine ⟨k, g ≫ t, ⟨t, rfl⟩, ?_⟩
    rintro l _ ⟨t', rfl⟩
    have h' := congrArg ((F.map t').app n) ht
    simp only [hcomp] at h'
    exact h'
  obtain ⟨k₁, t₁, -, ht₁⟩ := key ((F.obj i).δ 2 a) ((F.map f).app _ s)
    ((δ_naturality_apply _ _ _).trans (h₁.trans (hmap f s).symm)) (𝟙 i)
  obtain ⟨k₂, t₂, ⟨g₂, hg₂⟩, ht₂⟩ := key ((F.obj i).δ 0 b) ((F.map f).app _ s)
    ((δ_naturality_apply _ _ _).trans (h₂.trans (hmap f s).symm)) t₁
  obtain ⟨k₃, t₃, ⟨g₃, hg₃⟩, ht₃⟩ := key ((F.obj i).δ 0 a) ((F.obj i).δ 2 b)
    ((δ_naturality_apply _ _ _).trans (h₃.trans (δ_naturality_apply _ _ _).symm)) t₂
  obtain ⟨k₄, t₄, ⟨g₄, hg₄⟩, ht₄⟩ := key ((F.obj i).δ 1 a)
    ((F.obj i).σ 0 ((F.obj i).δ 1 ((F.map f).app _ s))) (by
      rw [δ_naturality_apply, σ_naturality_apply, δ_naturality_apply, hmap]
      exact h₄) t₃
  obtain ⟨k₅, t₅, ⟨g₅, hg₅⟩, ht₅⟩ := key ((F.obj i).δ 1 b)
    ((F.obj i).σ 0 ((F.obj i).δ 0 ((F.map f).app _ s))) (by
      rw [δ_naturality_apply, σ_naturality_apply, δ_naturality_apply, hmap]
      exact h₅) t₄
  refine ⟨k₅, f ≫ t₅, (isEquivalence_mk'_iff_exists _).2
    ⟨(F.map t₅).app _ a, (F.map t₅).app _ b, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hcomp, ← δ_naturality_apply]
    exact ht₁ t₅ ⟨g₂ ≫ g₃ ≫ g₄ ≫ g₅, by rw [reassoc_of% hg₂, reassoc_of% hg₃, reassoc_of% hg₄, hg₅]⟩
  · rw [← hcomp, ← δ_naturality_apply]
    exact ht₂ t₅ ⟨g₃ ≫ g₄ ≫ g₅, by rw [reassoc_of% hg₃, reassoc_of% hg₄, hg₅]⟩
  · rw [← δ_naturality_apply, ← δ_naturality_apply]
    exact ht₃ t₅ ⟨g₄ ≫ g₅, by rw [reassoc_of% hg₄, hg₅]⟩
  · rw [← hcomp, ← δ_naturality_apply, ← δ_naturality_apply, ← σ_naturality_apply]
    exact ht₄ t₅ ⟨g₅, hg₅⟩
  · rw [← hcomp, ← δ_naturality_apply, ← δ_naturality_apply, ← σ_naturality_apply]
    exact ht₅ t₅ ⟨𝟙 _, Category.comp_id _⟩

end SSet.Edge
