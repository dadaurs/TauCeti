/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Composition of dense subsites

Let `F : C ⥤ D` and `G : D ⥤ E` be functors which exhibit a site `(C, J)` as a dense subsite of
`(D, K)`, and `(D, K)` as a dense subsite of `(E, L)`. Then `F ⋙ G` exhibits `(C, J)` as a dense
subsite of `(E, L)` (`CategoryTheory.Functor.isDenseSubsite_comp`).

A dense subsite is only locally full and locally faithful. So the proof of these two properties for
`F ⋙ G` first refines a covering in `D` by objects of the form `F.obj Z` and then lifts the
morphisms from `D` to `C` locally.
-/

public section

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- The images of the morphisms of a sieve `S` on `X` cover `F X` if this holds locally: the
morphisms `z : Z ⟶ X` with `F z` in a covering sieve `T` have the property that the images of the
morphisms of the pullback of `S` along `z` cover `F Z`. -/
private lemma functorPushforward_mem_of_forall {K : GrothendieckTopology D} [F.IsCoverDense K]
    [F.IsLocallyFull K] {X : C} {S : Sieve X} {T : Sieve (F.obj X)} (hT : T ∈ K _)
    (h : ∀ ⦃Z : C⦄ (z : Z ⟶ X), T (F.map z) → (S.pullback z).functorPushforward F ∈ K _) :
    S.functorPushforward F ∈ K _ := by
  refine K.transitive (IsCoverDense.functorPullback_pushforward_covering ⟨T, hT⟩) _ ?_
  rintro W _ ⟨Z, z, g, hz, rfl⟩
  rw [Sieve.pullback_comp]
  refine K.pullback_stable g (K.superset_covering ?_ (h z hz))
  rintro V _ ⟨Y, y, a, hy, rfl⟩
  exact ⟨Y, y ≫ z, a, hy, by simp⟩

variable {E : Type u₃} [Category.{v₃} E] (G : D ⥤ E) (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (L : GrothendieckTopology E) [F.IsDenseSubsite J K]
  [G.IsDenseSubsite K L]

include J K in
/-- Cover-density of the composite. -/
private lemma isCoverDense_comp : (F ⋙ G).IsCoverDense L := by
  have := IsDenseSubsite.isCoverDense J K F
  have := IsDenseSubsite.isCoverDense K L G
  refine ⟨fun U ↦ L.transitive (G.is_cover_of_isCoverDense L U) _ ?_⟩
  rintro W _ ⟨⟨Y, f₁, f₂, rfl⟩⟩
  rw [Sieve.pullback_comp]
  refine L.pullback_stable f₁ (L.superset_covering ?_
    ((IsDenseSubsite.coverPreserving K L G).cover_preserve (F.is_cover_of_isCoverDense K Y)))
  rintro V _ ⟨Z, g, h, ⟨⟨X, a, b, rfl⟩⟩, rfl⟩
  exact ⟨⟨X, h ≫ G.map a, G.map b ≫ f₂, by simp⟩⟩

include J K in
/-- Local fullness of the composite. -/
private lemma isLocallyFull_comp : (F ⋙ G).IsLocallyFull L := by
  have := IsDenseSubsite.isCoverDense J K F
  have := IsDenseSubsite.isLocallyFull J K F
  have := IsDenseSubsite.isLocallyFull K L G
  refine ⟨fun {U V} f ↦ ?_⟩
  have hf : G.imageSieve f ∈ K (F.obj U) := by
    rw [← G.functorPushforward_mem_iff K L]
    exact G.functorPushforward_imageSieve_mem L f
  rw [Sieve.functorPushforward_comp]
  refine (IsDenseSubsite.coverPreserving K L G).cover_preserve
    (F.functorPushforward_mem_of_forall hf fun Z z ⟨l, hl⟩ ↦
      K.superset_covering (Sieve.functorPushforward_monotone F _ ?_)
        (F.functorPushforward_imageSieve_mem K l))
  rintro W w ⟨a, ha⟩
  exact ⟨a, by simp [ha, hl]⟩

include J K in
/-- Local faithfulness of the composite. -/
private lemma isLocallyFaithful_comp : (F ⋙ G).IsLocallyFaithful L := by
  have := IsDenseSubsite.isCoverDense J K F
  have := IsDenseSubsite.isLocallyFull J K F
  have := IsDenseSubsite.isLocallyFaithful J K F
  have := IsDenseSubsite.isLocallyFaithful K L G
  refine ⟨fun {U V} a b e ↦ ?_⟩
  have h : Sieve.equalizer (F.map a) (F.map b) ∈ K (F.obj U) := by
    rw [← G.functorPushforward_mem_iff K L]
    exact G.functorPushforward_equalizer_mem L _ _ e
  rw [Sieve.functorPushforward_comp]
  refine (IsDenseSubsite.coverPreserving K L G).cover_preserve
    (F.functorPushforward_mem_of_forall h fun Z z hz ↦
      K.superset_covering (Sieve.functorPushforward_monotone F _ ?_)
        (F.functorPushforward_equalizer_mem K (z ≫ a) (z ≫ b) (by simpa using hz)))
  intro W w hw
  simpa using hw

include K in
/-- **Dense subsites compose.** If `F : C ⥤ D` and `G : D ⥤ E` exhibit `(C, J)` as a dense subsite
of `(D, K)` and `(D, K)` as a dense subsite of `(E, L)`, then `F ⋙ G` exhibits `(C, J)` as a dense
subsite of `(E, L)`. -/
theorem isDenseSubsite_comp : (F ⋙ G).IsDenseSubsite J L where
  isCoverDense' := isCoverDense_comp F G J K L
  isLocallyFull' := isLocallyFull_comp F G J K L
  isLocallyFaithful' := isLocallyFaithful_comp F G J K L
  functorPushforward_mem_iff {X S} := by
    rw [Sieve.functorPushforward_comp]
    exact (G.functorPushforward_mem_iff K L).trans (F.functorPushforward_mem_iff J K)

end CategoryTheory.Functor
