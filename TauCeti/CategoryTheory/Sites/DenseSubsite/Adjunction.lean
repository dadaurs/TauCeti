/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# The right adjoint of a dense subsite

Let `F : C ⥤ D` be a fully faithful functor which exhibits a site `(C, J)` as a dense subsite of
`(D, K)`, and let `G : D ⥤ C` be right adjoint to `F`. Then `G` exhibits `(D, K)` as a dense subsite
of `(C, J)` (`CategoryTheory.Adjunction.isDenseSubsite_rightAdjoint`). In particular `G` is
continuous, so for a sheaf `P` on `C` the presheaf `X ↦ P(G(X))` is a sheaf on `D`. This gives a
quasi-inverse to the restriction of sheaves from `D` to `C`, for suitable coefficients.

For example, let `C` be a full subcategory of a category `D` of schemes such that every object `X`
of `D` has a universal morphism `G(X) ⟶ X` from an object of `C`, and suppose that this morphism is
a covering. Then a sheaf on `C` extends to `D` by the formula `X ↦ P(G(X))`.
-/

public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (J : GrothendieckTopology C) (K : GrothendieckTopology D)

include adj

/-- If a sieve on `X` contains the counit `ε_X : F(G(X)) ⟶ X`, then its image under `G` contains the
isomorphism `G(ε_X)`, so that it is a covering. -/
private lemma functorPushforward_mem_of_counit_mem {X : D} {S : Sieve X}
    (hS : S (adj.counit.app X)) : S.functorPushforward G ∈ J (G.obj X) := by
  have h : S.functorPushforward G (G.map (adj.counit.app X)) :=
    Sieve.image_mem_functorPushforward _ _ hS
  have h' := (S.functorPushforward G).downward_closed h (adj.unit.app (G.obj X))
  rw [adj.right_triangle_components, Sieve.id_mem_iff_eq_top] at h'
  rw [h']
  exact J.top_mem _

/-- **The right adjoint of a dense subsite is a dense subsite.** If a fully faithful functor `F`
exhibits `(C, J)` as a dense subsite of `(D, K)`, then its right adjoint `G` exhibits `(D, K)` as a
dense subsite of `(C, J)`. -/
theorem isDenseSubsite_rightAdjoint [F.Full] [F.Faithful] [F.IsDenseSubsite J K] :
    G.IsDenseSubsite K J where
  isCoverDense' := ⟨fun U ↦ by
    have h : Sieve.coverByImage G U (𝟙 U) :=
      ⟨⟨F.obj U, adj.unit.app U, inv (adj.unit.app U), by simp⟩⟩
    rw [Sieve.id_mem_iff_eq_top] at h
    rw [h]
    exact J.top_mem _⟩
  isLocallyFull' := ⟨fun {X Y} f ↦ adj.functorPushforward_mem_of_counit_mem J
    ⟨F.map f ≫ adj.counit.app Y, by
      rw [← cancel_epi (adj.unit.app (G.obj X))]
      simp⟩⟩
  isLocallyFaithful' := ⟨fun {X Y} f₁ f₂ h ↦ adj.functorPushforward_mem_of_counit_mem J (by
    rw [Sieve.equalizer_apply, ← adj.counit_naturality, ← adj.counit_naturality, h])⟩
  functorPushforward_mem_iff {X S} := by
    have := Functor.IsDenseSubsite.isCoverDense J K F
    refine ⟨fun h ↦ K.transitive (F.is_cover_of_isCoverDense K X) _ ?_, fun h ↦
      ((adj.isCocontinuous_iff_coverPreserving J K).1 inferInstance).cover_preserve h⟩
    -- A morphism `F Z ⟶ X` is `F z ≫ ε_X` for `z : Z ⟶ G X`, and `G S` covers `G X`.
    rintro W _ ⟨⟨Z, a, b, rfl⟩⟩
    rw [Sieve.pullback_comp]
    refine K.pullback_stable a (K.superset_covering ?_
      (K.pullback_stable (F.map (adj.homEquiv _ _ b))
        ((Functor.IsDenseSubsite.coverPreserving J K F).cover_preserve h)))
    rintro V f ⟨U, u, v, ⟨Y, s, t, hs, rfl⟩, e⟩
    have : f ≫ b = (v ≫ F.map t ≫ adj.counit.app Y) ≫ s := by
      have hb : F.map (adj.homEquiv _ _ b) ≫ adj.counit.app X = b := by
        simp [adj.homEquiv_unit]
      rw [← hb, reassoc_of% e, F.map_comp]
      simp
    rw [Sieve.pullback_apply, this]
    exact S.downward_closed hs _

end CategoryTheory.Adjunction
