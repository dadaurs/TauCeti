/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Tensor products of morphisms between the values of two monoidal functors

Let `F : A ⥤ E` be an oplax monoidal functor and `G : B ⥤ E` a lax monoidal functor. Morphisms
`φ : F.obj M ⟶ G.obj M'` and `ψ : F.obj N ⟶ G.obj N'` have a tensor product
`F.obj (M ⊗ N) ⟶ G.obj (M' ⊗ N')`, the composite

`δ F M N ≫ (φ ⊗ₘ ψ) ≫ μ G M' N'`,

with unit `η F ≫ ε G : F.obj (𝟙_ A) ⟶ G.obj (𝟙_ B)`. This file shows that the associators, the
unitors and the tensor products of morphisms of `A` and `B` are compatible with this operation, and
so are the braidings if `F` is braided and `G` is lax braided. If `F` and `G` are strong monoidal,
then in the presence of exact pairings of `M` with `N` and of `M'` with `N'`, the evaluations and
coevaluations are compatible with the product of an isomorphism `e : F.obj M ≅ G.obj M'` and the
mate `F.obj N ⟶ G.obj N'` of its inverse.

Such morphisms are the transition morphisms of descent data, with `F` and `G` two pullback functors
to a common category. The results of this file are the compatibilities that make a tensor product
and a dual of descent data (see `TauCeti.CategoryTheory.Sites.Descent.Monoidal.DescentData` and
`TauCeti.CategoryTheory.Sites.Descent.Monoidal.Dual`).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E]

namespace Monoidal

section Coherence

variable (F : A ⥤ E) (G : B ⥤ E) [F.OplaxMonoidal] [G.LaxMonoidal]
  {M N P : A} {M' N' P' : B} (φ : F.obj M ⟶ G.obj M') (ψ : F.obj N ⟶ G.obj N')
  (χ : F.obj P ⟶ G.obj P')

/-- The tensor product of morphisms from the values of an oplax monoidal functor to those of a lax
monoidal functor is associative. -/
lemma map_associator_hom_comp_δ_tensorHom_μ :
    F.map (α_ M N P).hom ≫
        δ F _ _ ≫ (φ ⊗ₘ (δ F _ _ ≫ (ψ ⊗ₘ χ) ≫ μ G _ _)) ≫ μ G _ _ =
      (δ F _ _ ≫ ((δ F _ _ ≫ (φ ⊗ₘ ψ) ≫ μ G _ _) ⊗ₘ χ) ≫ μ G _ _) ≫
        G.map (α_ M' N' P').hom := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_tensorHom_assoc, ← OplaxMonoidal.associativity_assoc,
    ← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc,
    ← whiskerRight_comp_tensorHom_assoc, ← tensorHom_comp_whiskerRight_assoc,
    LaxMonoidal.associativity]

/-- The morphism `η F ≫ ε G` is a left unit for the tensor product of morphisms from the values of
an oplax monoidal functor to those of a lax monoidal functor. -/
lemma map_leftUnitor_hom_comp :
    F.map (λ_ M).hom ≫ φ =
      (δ F _ _ ≫ ((η F ≫ ε G) ⊗ₘ φ) ≫ μ G _ _) ≫ G.map (λ_ M').hom := by
  simp [tensorHom_def', whisker_exchange_assoc]

/-- The morphism `η F ≫ ε G` is a right unit for the tensor product of morphisms from the values
of an oplax monoidal functor to those of a lax monoidal functor. -/
lemma map_rightUnitor_hom_comp :
    F.map (ρ_ M).hom ≫ φ =
      (δ F _ _ ≫ (φ ⊗ₘ (η F ≫ ε G)) ≫ μ G _ _) ≫ G.map (ρ_ M').hom := by
  simp [tensorHom_def, ← whisker_exchange_assoc]

variable {F G φ ψ} in
/-- The tensor product of morphisms from the values of an oplax monoidal functor to those of a lax
monoidal functor is functorial: the tensor product of two commutative squares is a commutative
square. -/
lemma map_tensorHom_comp_δ_tensorHom_μ {M₁ N₁ : A} {M₁' N₁' : B} {φ₁ : F.obj M₁ ⟶ G.obj M₁'}
    {ψ₁ : F.obj N₁ ⟶ G.obj N₁'} {a : M ⟶ M₁} {b : N ⟶ N₁} {a' : M' ⟶ M₁'} {b' : N' ⟶ N₁'}
    (ha : F.map a ≫ φ₁ = φ ≫ G.map a') (hb : F.map b ≫ ψ₁ = ψ ≫ G.map b') :
    F.map (a ⊗ₘ b) ≫ δ F _ _ ≫ (φ₁ ⊗ₘ ψ₁) ≫ μ G _ _ =
      (δ F _ _ ≫ (φ ⊗ₘ ψ) ≫ μ G _ _) ≫ G.map (a' ⊗ₘ b') := by
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, ha, hb,
    ← tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, μ_natural]

end Coherence

section ExactPairing

variable (F : A ⥤ E) (G : B ⥤ E) [F.Monoidal] [G.Monoidal]
  (M N : A) (M' N' : B) [ExactPairing M N] [ExactPairing M' N'] (e : F.obj M ≅ G.obj M')

/-- For exact pairings of `M` with `N` and of `M'` with `N'`, the evaluations are compatible with
the tensor product of an isomorphism `e : F.obj M ≅ G.obj M'` and the mate of its inverse. -/
lemma map_evaluation_comp_η_ε :
    F.map (ε_ M N) ≫ η F ≫ ε G =
      (δ F _ _ ≫
          (ExactPairing.rightMate (G.mapExactPairing M' N') (F.mapExactPairing M N) e.inv ⊗ₘ
            e.hom) ≫ μ G _ _) ≫ G.map (ε_ M' N') := by
  have h := ExactPairing.rightMate_comp_evaluation (G.mapExactPairing M' N')
    (F.mapExactPairing M N) e.inv
  rw [mapExactPairing_evaluation, mapExactPairing_evaluation] at h
  rw [← cancel_epi (μ F N M), ← cancel_mono (η G)]
  simp [tensorHom_def', h, -μ_natural_left, -μ_natural_right]

/-- For exact pairings of `M` with `N` and of `M'` with `N'`, the coevaluations are compatible with
the tensor product of an isomorphism `e : F.obj M ≅ G.obj M'` and the mate of its inverse. -/
lemma map_coevaluation_comp_δ_tensorHom_μ :
    F.map (η_ M N) ≫ δ F _ _ ≫
        (e.hom ⊗ₘ
          ExactPairing.rightMate (G.mapExactPairing M' N') (F.mapExactPairing M N) e.inv) ≫
        μ G _ _ =
      (η F ≫ ε G) ≫ G.map (η_ M' N') := by
  have h := ExactPairing.coevaluation_comp_rightMate (G.mapExactPairing M' N')
    (F.mapExactPairing M N) e.inv
  rw [mapExactPairing_coevaluation, mapExactPairing_coevaluation] at h
  rw [← cancel_epi (ε F), ← cancel_mono (δ G M' N')]
  simp only [Category.assoc] at h
  simp [tensorHom_def', reassoc_of% h, -δ_natural_left, -δ_natural_right]

end ExactPairing

end Monoidal

/-- The tensor product of morphisms from the values of a braided functor to those of a lax braided
functor is compatible with the braidings. -/
lemma Braided.map_braiding_hom_comp_δ_tensorHom_μ [BraidedCategory A] [BraidedCategory B]
    [BraidedCategory E] (F : A ⥤ E) (G : B ⥤ E) [F.Braided] [G.LaxBraided] {M N : A} {M' N' : B}
    (φ : F.obj M ⟶ G.obj M') (ψ : F.obj N ⟶ G.obj N') :
    F.map (β_ M N).hom ≫ δ F _ _ ≫ (ψ ⊗ₘ φ) ≫ μ G _ _ =
      (δ F _ _ ≫ (φ ⊗ₘ ψ) ≫ μ G _ _) ≫ G.map (β_ M' N').hom := by
  simp [map_braiding, LaxBraided.braided, -μ_natural]

end CategoryTheory.Functor
