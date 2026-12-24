/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Slices of dense subsites

Let `F : C ⥤ D` be a functor which exhibits the site `(C, J)` as a dense subsite of `(D, K)`.
For every object `X` of `C`, the functor `Over.post F : Over X ⥤ Over (F.obj X)` exhibits the slice
site over `X` as a dense subsite of the slice site over `F.obj X`
(`CategoryTheory.Over.isDenseSubsite_post`). In particular it is continuous, so sheaves on the slice
over `F.obj X` restrict to sheaves on the slice over `X`, and this restriction is an equivalence for
suitable coefficients.

The functor `F` need not be full or faithful. A dense subsite is only locally full and locally
faithful, and these two properties and cover-density pass to slices separately
(`CategoryTheory.Over.isLocallyFull_post`, `CategoryTheory.Over.isLocallyFaithful_post`,
`CategoryTheory.Over.isCoverDense_post`).

## References

* The Stacks Project, Lemma 7.29.1 (tag 03A0), for the comparison of sheaves on a dense subsite with
  sheaves on the ambient site.
-/

public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Over

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (X : C)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- If `F` is cover-dense and locally full for `K`, then `Over.post F` is cover-dense for the
topology induced by `K` on the slice over `F.obj X`. -/
instance isCoverDense_post [F.IsCoverDense K] [F.IsLocallyFull K] :
    (Over.post (X := X) F).IsCoverDense (K.over (F.obj X)) := by
  refine ⟨fun U ↦ ?_⟩
  rw [GrothendieckTopology.mem_over_iff]
  refine K.transitive (F.is_cover_of_isCoverDense K U.left) _ ?_
  rintro W _ ⟨⟨Y, f₁, f₂, rfl⟩⟩
  rw [Sieve.pullback_comp]
  -- Locally on `F.obj Y`, the morphism `F.obj Y ⟶ U.left ⟶ F.obj X` comes from a morphism to `X`.
  refine K.pullback_stable f₁ (K.superset_covering ?_
    (F.functorPushforward_imageSieve_mem K (f₂ ≫ U.hom)))
  rintro V _ ⟨Z, g, h, ⟨a, ha⟩, rfl⟩
  rw [Sieve.pullback_apply, Sieve.overEquiv_iff]
  exact ⟨⟨Over.mk a, Over.homMk h (by simp [ha]), Over.homMk (F.map g ≫ f₂) (by simp [ha]),
    by ext; simp⟩⟩

/-- If `F` is locally faithful for `K`, then `Over.post F` is locally faithful for the topology
induced by `K` on the slice over `F.obj X`. -/
instance isLocallyFaithful_post [F.IsLocallyFaithful K] :
    (Over.post (X := X) F).IsLocallyFaithful (K.over (F.obj X)) := by
  refine ⟨fun {U V} f₁ f₂ e ↦ ?_⟩
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_functorPushforward_post]
  refine K.superset_covering (Sieve.functorPushforward_monotone F _ ?_)
    (F.functorPushforward_equalizer_mem K f₁.left f₂.left congr($(e).left))
  intro W g hg
  rw [Sieve.overEquiv_iff]
  exact Over.OverMorphism.ext hg

/-- If `F` is locally full and locally faithful for `K`, then `Over.post F` is locally full for the
topology induced by `K` on the slice over `F.obj X`. Local faithfulness serves to make local
preimages of a morphism over `F.obj X` compatible with the morphisms to `X`. -/
instance isLocallyFull_post [F.IsLocallyFull K] [F.IsLocallyFaithful K] :
    (Over.post (X := X) F).IsLocallyFull (K.over (F.obj X)) := by
  refine ⟨fun {U V} f ↦ ?_⟩
  have hf : f.left ≫ F.map V.hom = F.map U.hom := by simpa using Over.w f
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_functorPushforward_post]
  refine K.transitive (F.functorPushforward_imageSieve_mem K f.left) _ ?_
  rintro W _ ⟨Z, g, h, ⟨a, ha⟩, rfl⟩
  rw [Sieve.pullback_comp]
  -- The local preimage `a` of `f.left` is a morphism over `X` after a further localization.
  refine K.pullback_stable h (K.superset_covering ?_
    (F.functorPushforward_equalizer_mem K (a ≫ V.hom) (g ≫ U.hom) (by simp [ha, hf])))
  rintro T _ ⟨Z', g', h', hg', rfl⟩
  refine ⟨Z', g' ≫ g, h', ?_, by simp⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨Over.homMk (g' ≫ a) (by simpa using hg'), by ext; simp [ha]⟩

/-- The slices of a dense subsite are dense subsites of the slices. -/
instance isDenseSubsite_post [F.IsDenseSubsite J K] :
    (Over.post (X := X) F).IsDenseSubsite (J.over X) (K.over (F.obj X)) :=
  have := Functor.IsDenseSubsite.isCoverDense J K F
  have := Functor.IsDenseSubsite.isLocallyFull J K F
  have := Functor.IsDenseSubsite.isLocallyFaithful J K F
  { functorPushforward_mem_iff {U S} := by
      rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
        Sieve.overEquiv_functorPushforward_post]
      exact Functor.functorPushforward_mem_iff J K F }

end CategoryTheory.Over
