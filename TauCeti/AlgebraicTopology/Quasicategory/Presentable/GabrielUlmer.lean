/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Ind
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Density
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Gabriel–Ulmer duality for quasicategories

Let `κ` be a regular cardinal. We prove that the functor `C ↦ C^κ` from the quasicategory
`PrLCardinal κ` of `κ`-presentable quasicategories, and functors that preserve small colimits and
`κ`-compact objects, to the quasicategory `RexCardinal κ` of essentially small idempotent complete
quasicategories with `κ`-small colimits is a categorical equivalence.

Full faithfulness is `SSet.isFullyFaithful_compactObjectsFunctor`. For the essential surjectivity we
replace an object `A` of `RexCardinal κ` by a small model `L`. The Yoneda embedding of `L` into the
presheaves of spaces on `L` is fully faithful with compact values, which generate under small
colimits, and `A` is recovered as the `κ`-compact objects of a localization of the presheaves.

## Main results

* `SSet.isCategoricalEquivalence_compactObjectsFunctor`: Gabriel–Ulmer duality.
* `SSet.IsRexObject.exists_isCategoricalEquivalence_compactPart`: an object of `RexCardinal κ` is
  equivalent to the `κ`-compact objects of a `κ`-presentable quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.8 and Proposition 5.5.7.10.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture II.
-/

public section

open CategoryTheory Simplicial

universe w

namespace SSet

open HomotopyCategory QCat

variable {κ : Cardinal.{w}}

/-- An object of `RexCardinal κ` is equivalent to the quasicategory of `κ`-compact objects of a
`κ`-presentable quasicategory of local objects in presheaves of spaces on a small quasicategory. The
equivalence is a zigzag through a small model. -/
theorem IsRexObject.exists_isCategoricalEquivalence_compactPart_locals (hκ : κ.IsRegular)
    {A : QCat.{w + 1}} (hA : IsRexObject κ A) :
    ∃ (L : SSet.{w + 1}) (_ : Quasicategory L) (_ : Small.{w} (Σ n : ℕ, L _⦋n⦌))
      (W : Set ((presheaves L) _⦋1⦌)), HasCompactEndpoints W κ ∧
        cardinalPresentableObjects.{w, w + 1} κ
          (locals (C := ⟨presheaves L, inferInstance⟩) W) ∧
        ∃ f : A ⟶ compactPart (locals (C := ⟨presheaves L, inferInstance⟩) W) κ,
          IsCategoricalEquivalence f := by
  obtain ⟨L, _, f, hf, hL⟩ := IsRexObject.exists_small_model.{w, w + 1} hA
  let L' : SSet.{w + 1} := uliftFunctor.{w + 1, w}.obj L
  have : Small.{w} (Σ n : ℕ, L' _⦋n⦌) := small_sigma_uliftFunctor.{w, w, w + 1} L
  obtain ⟨W, -, hW, hD, g, hg⟩ :=
    SSet.exists_isCategoricalEquivalence_compactPart_locals.{w, w + 1}
      (A := ⟨L', inferInstance⟩) (C := ⟨presheaves L', inferInstance⟩) hκ hL
      (ObjectProperty.homMk (yonedaEmbedding L'))
      (yonedaEmbedding.isWeakHomotopyEquivalence_map)
      (fun a ↦ yonedaEmbedding.isCardinalCompact a κ) fun x ↦ by
        obtain ⟨K, r, c, hK, hc, rfl⟩ := yonedaEmbedding.exists_isColimit x
        exact ⟨K, hK, _, fun k ↦ ⟨r.app _ k, rfl⟩, c, hc, ⟨Iso.refl _⟩⟩
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  exact ⟨L', inferInstance, inferInstance, W, hW, hD, e.inv ≫ g,
    ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩).comp hg⟩

/-- An object of `RexCardinal κ` is equivalent to the quasicategory of `κ`-compact objects of a
`κ`-presentable quasicategory. -/
theorem IsRexObject.exists_isCategoricalEquivalence_compactPart (hκ : κ.IsRegular)
    {A : QCat.{w + 1}} (hA : IsRexObject κ A) :
    ∃ D : QCat.{w + 1}, cardinalPresentableObjects.{w, w + 1} κ D ∧
      ∃ f : A ⟶ compactPart D κ, IsCategoricalEquivalence f := by
  obtain ⟨_, _, _, _, _, h⟩ := hA.exists_isCategoricalEquivalence_compactPart_locals hκ
  exact ⟨_, h⟩

/-- **Gabriel–Ulmer duality.** For a regular cardinal `κ`, the functor `C ↦ C^κ` is a categorical
equivalence from the quasicategory `PrLCardinal κ` of `κ`-presentable quasicategories to the
quasicategory `RexCardinal κ` of essentially small idempotent complete quasicategories with
`κ`-small colimits. -/
theorem isCategoricalEquivalence_compactObjectsFunctor (hκ : κ.IsRegular) :
    IsCategoricalEquivalence (X := ⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩)
      (Y := ⟨RexCardinal.{w, w + 1} κ, inferInstance⟩)
      (ObjectProperty.homMk (compactObjectsFunctor.{w, w + 1} κ)) := by
  refine (isCategoricalEquivalence_iff _).2
    ⟨isWeakHomotopyEquivalence_rightMappingSpace_map_compactObjectsFunctor κ, fun y ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ : ∃ (A : QCat.{w + 1}) (hA : IsRexObject.{w} κ A),
      CatInftyΔ.vertex _ _ A hA = y := by
    let E := CatInftyΔ.objEquiv (IsRexObject.{w, w + 1} κ) (preservesCardinalSmallColimits.{w} κ)
    exact ⟨(E y).val, (E y).property, E.injective (CatInftyΔ.objEquiv_vertex _ _ _ _)⟩
  obtain ⟨D, hD, f, hf⟩ := hA.exists_isCategoricalEquivalence_compactPart hκ
  exact exists_isEquivalence_compactObjectsFunctor hA hD f hf

end SSet
