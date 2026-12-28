/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CompactificationGluing
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridGluing

/-!
# Gluing diagrams along the cartesian nerve

Let `C` be a category with pullbacks and let `E₁`, `E₂` be classes of morphisms that contain the
identities, are stable under base change and satisfy the usual cancellation property. Suppose that
every morphism of `C` is a morphism of `E₂` followed by one of `E₁`. Then a diagram on `C` with
values in a quasicategory `Q` is the same as a diagram on the diagonal cartesian nerve of
`(C, E₁, E₂)`. In other words, a functor out of `C` can be glued from its restrictions to `E₁` and
`E₂` together with a coherent choice of base change squares.

The comparison factors through the nerve of marked commuting grids. The passage from cartesian to
commuting grids is by cartesianization, and the passage from commuting grids to chains is by
compactification.

## Main declarations

* `TauCeti.cartesianNerveToNerve_isEquivalence_hoFunctor`: restriction along the diagonal is an
  equivalence on homotopy categories of diagrams.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Corollary 0.2.
-/

public section

open CategoryTheory SSet

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- **Gluing along the cartesian nerve.** If every morphism factors as a morphism of `E₂` followed
by one of `E₁`, then restriction from the nerve of `C` to its diagonal cartesian nerve induces an
equivalence on homotopy categories of diagrams in every quasicategory.

Only pullbacks along morphisms of `E₁` are used, and `E₂` need only be stable under base change
along them if the morphisms in both classes are stable under arbitrary base change. All of this
holds if `C` has pullbacks and `E₁` and `E₂` are stable under base change. -/
theorem cartesianNerveToNerve_isEquivalence_hoFunctor
    [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.HasPullbacks] [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChangeAgainst E₁]
    [(E₁ ⊓ E₂).IsStableUnderBaseChange]
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (SSet.hoFunctor.map
      ((MonoidalClosed.pre (cartesianNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  have : E₁.HasOfPostcompProperty E₁ := ⟨fun f g hg hfg ↦ (h₁ f g hg).mp hfg⟩
  have : E₁.IsStableUnderComposition := ⟨fun f g hf hg ↦ (h₁ f g hg).mpr hf⟩
  have : E₂.IsStableUnderComposition := ⟨fun f g hf hg ↦ (h₂ f g hg).mpr hf⟩
  rw [← cartesianNerveToCommutingGridNerve_comp_commutingGridNerveToNerve]
  exact (isEquivalence_hoFunctor_map_pre_comp_iff _ _ Q
    (cartesianNerveToCommutingGridNerve_isEquivalence_hoFunctor h₁ h₂ Q)).mpr
      (commutingGridNerveToNerve_isEquivalence_hoFunctor h₁ hfac Q)

end TauCeti
