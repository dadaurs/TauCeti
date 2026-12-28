/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Multigrid.Bisimplicial
public import TauCeti.CategoryTheory.MorphismProperty.FactorizationClosure

/-!
# The gluing theorem for cartesian multinerves

Let `C` be a category with pullbacks and let `E₀, E₁, E₂` and `E k`, for `k` in a finite set `κ`,
be classes of morphisms of `C` containing the identities. Suppose that `E₁` and `E₂` are contained
in `E₀`, that `E₀` is stable under composition, that `E₁` and `E₂` are admissible, that every
morphism of `E₀` is a morphism of `E₂` followed by one of `E₁`, and that every `E k` is stable
under base change along `E₁`. We prove that the map

`δ*_{k,L} N(C)^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} N(C)^cart_{E₀,E₃,…,E_k}`

is a categorical equivalence, for every set `L` of reversed directions among those in `κ`. This is
Theorem 0.1 of Liu and Zheng.

The two simplicial sets are the diagonals of bisimplicial sets whose rows are the cartesian nerve
and the nerve of the category of cartesian multigrids of a fixed size in the directions of `κ`.
The gluing theorem for two directions shows that the map is an equivalence on every row, hence on
diagonals.

## Main results

* `TauCeti.weakCategoricalEquivalences_cartesianMultinerveDiagonal`: the gluing theorem.
* `TauCeti.cartesianMultinerveDiagonal_isEquivalence_hoFunctor`: its form for the homotopy
  categories of diagrams.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 0.1.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {κ : Type} [Finite κ]
  {E₀ E₁ E₂ : MorphismProperty C} [E₀.IsStableUnderComposition] {E : κ → MorphismProperty C}
  [E₁.ContainsIdentities] [E₂.ContainsIdentities] [E₁.IsStableUnderBaseChange]
  [E₂.IsStableUnderBaseChange] [∀ k, (E k).IsStableUnderBaseChangeAgainst E₁]

/-- **The gluing theorem for cartesian multinerves.** Let `C` be a category with pullbacks, `E₀` a
class of morphisms stable under composition, and `E₁` and `E₂` admissible subclasses of `E₀` such
that every morphism of `E₀` is a morphism of `E₂` followed by one of `E₁`. Let `E k` be finitely
many classes stable under base change along `E₁`. Then restriction to the diagonal of the first two
directions
`δ*_{k,L} N(C)^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} N(C)^cart_{E₀,E₃,…,E_k}`
is a weak categorical equivalence, for every set `L` of reversed directions. -/
theorem weakCategoricalEquivalences_cartesianMultinerveDiagonal (L : Set κ) (h₁₀ : E₁ ≤ E₀)
    (h₂₀ : E₂ ≤ E₀)
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), E₀ f →
      ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f) :
    SSet.weakCategoricalEquivalences (cartesianMultinerveDiagonal E L h₁₀ h₂₀) := by
  have : E₀.IsMultiplicative := { id_mem X := h₁₀ _ (E₁.id_mem X) }
  have : E₁.IsMultiplicative := { comp_mem f g hf hg := (h₁ f g hg).mpr hf }
  have : E₂.IsMultiplicative := { comp_mem f g hf hg := (h₂ f g hg).mpr hf }
  have : E₁.HasOfPostcompProperty E₁ := ⟨fun f g hg ↦ (h₁ f g hg).mp⟩
  have : E₂.HasOfPostcompProperty E₂ := ⟨fun f g hg ↦ (h₂ f g hg).mp⟩
  have : E₀.HasOfPostcompProperty E₀ := hasOfPostcompProperty_of_factorization h₁₀ h₂₀ hfac
  have := isIso_diagMultigridCartesianNerveTo (L := L) (E := E) h₁₀ h₂₀
  refine SSet.weakCategoricalEquivalences.of_precomp
    (diagMultigridCartesianNerveTo L E₂ E h₁₀) _ (SSet.weakCategoricalEquivalences.of_isIso _) ?_
  rw [diagMultigridCartesianNerveTo_comp_diagonal]
  refine SSet.weakCategoricalEquivalences.comp_mem _ _ (.diag_map _ fun k ↦ ?_)
    (SSet.weakCategoricalEquivalences.of_isIso _)
  exact CartesianMultigridCat.weakCategoricalEquivalences_cartesianNerveToNerve h₁₀ h₁ h₂ hfac

/-- **The gluing theorem for cartesian multinerves**, in terms of diagrams: under the hypotheses of
`weakCategoricalEquivalences_cartesianMultinerveDiagonal`, restriction along
`δ*_{k,L} N(C)^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} N(C)^cart_{E₀,E₃,…,E_k}` is an equivalence on
homotopy categories of diagrams in every quasicategory. -/
theorem cartesianMultinerveDiagonal_isEquivalence_hoFunctor (L : Set κ) (h₁₀ : E₁ ≤ E₀)
    (h₂₀ : E₂ ≤ E₀)
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), E₀ f →
      ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (SSet.hoFunctor.map ((MonoidalClosed.pre
      (cartesianMultinerveDiagonal E L h₁₀ h₂₀)).app Q)).toFunctor.IsEquivalence :=
  (SSet.weakCategoricalEquivalences_iff _).mp
    (weakCategoricalEquivalences_cartesianMultinerveDiagonal L h₁₀ h₂₀ h₁ h₂ hfac) Q

end TauCeti
