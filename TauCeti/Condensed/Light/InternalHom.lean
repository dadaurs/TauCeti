/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.TwoVariable
public import TauCeti.Condensed.Light.BinaryTensorProduct
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom.Yoneda

/-!
# The internal Hom of light condensed spectra

The functor `(M, N) ↦ M ⊗ N` on light condensed spectra preserves small colimits in each variable.
By the adjoint functor theorem it has a right adjoint `Hom(N, M)` in the first variable, which is
a functor of `N` and `M`. Let `α` be a map of light condensed spectra. Then `Hom(α, M)` is an
equivalence if and only if, for every light condensed spectrum `X`, precomposition with `X ⊗ α`
is an equivalence of spaces of maps to `M`.

## Main definitions

* `LightProfinite.condensedSpectra.internalHom`: the functor `(N, M) ↦ Hom(N, M)`.

## Main results

* `LightProfinite.condensedSpectra.nonempty_adjunction_internalHom`: `- ⊗ N` is left adjoint to
  `Hom(N, -)`.
* `LightProfinite.condensedSpectra.isEquivalence_internalHomTo_map_iff`: the maps which are
  inverted by `Hom(-, M)`.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lecture 5.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  ColimitSketch TauCeti SSet.QCat

namespace LightProfinite.condensedSpectra

/-- Light condensed spectra, as an object of the category of quasicategories. -/
noncomputable abbrev qCat : QCat.{u + 1} := ⟨condensedSpectra.{u}, inferInstance⟩

/-- The functor `M ↦ M ⊗ N` has a right adjoint. -/
theorem exists_adjunction_tensorRightFunctor (N : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    ∃ R : qCat.{u} ⟶ qCat.{u}, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (tensorRightFunctor N) : qCat.{u} ⟶ qCat.{u}) R) :=
  have : PreservesColimitsOfSize.{u, u + 1}
      (ObjectProperty.homMk (tensorRightFunctor N) : qCat.{u} ⟶ qCat.{u}).hom :=
    (preservesColimitsOfShapes_smallShape_iff _).1 (preservesColimits_tensorRightFunctor N)
  have : (condensedSpectra.{u} : SSet).IsLocallySmall := cocompleteStable_condensedSpectra.2.2
  QCat.exists_adjunction_of_preservesColimitsOfSize.{u, u + 1} _

/-- The functor `N ↦ M ⊗ N` has a right adjoint. -/
theorem exists_adjunction_tensorLeftFunctor (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    ∃ R : qCat.{u} ⟶ qCat.{u}, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (tensorLeftFunctor M) : qCat.{u} ⟶ qCat.{u}) R) :=
  have : PreservesColimitsOfSize.{u, u + 1}
      (ObjectProperty.homMk (tensorLeftFunctor M) : qCat.{u} ⟶ qCat.{u}).hom :=
    (preservesColimitsOfShapes_smallShape_iff _).1 (preservesColimits_tensorLeftFunctor M)
  have : (condensedSpectra.{u} : SSet).IsLocallySmall := cocompleteStable_condensedSpectra.2.2
  QCat.exists_adjunction_of_preservesColimitsOfSize.{u, u + 1} _

/-- **The internal Hom** of light condensed spectra, as a functor `(N, M) ↦ Hom(N, M)`,
contravariant in `N`. -/
noncomputable def internalHom :
    (condensedSpectra.{u} : SSet).op ⊗ condensedSpectra.{u} ⟶ condensedSpectra.{u} :=
  (exists_isRightAdjoint₂ (X := qCat.{u}) (N := qCat.{u}) (D := qCat.{u}) tensor.{u}
    exists_adjunction_tensorRightFunctor).choose

/-- The internal Hom is right adjoint to the tensor product, as a functor of both variables. -/
theorem isRightAdjoint₂_internalHom :
    IsRightAdjoint₂ (X := qCat.{u}) (N := qCat.{u}) (D := qCat.{u}) tensor.{u} internalHom.{u} :=
  (exists_isRightAdjoint₂ (X := qCat.{u}) (N := qCat.{u}) (D := qCat.{u}) tensor.{u}
    exists_adjunction_tensorRightFunctor).choose_spec

/-- The functor `M ↦ Hom(N, M)`. -/
noncomputable abbrev internalHomFrom (N : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    condensedSpectra.{u} ⟶ condensedSpectra.{u} := fixFst internalHom.{u} N

/-- The functor `N ↦ Hom(N, M)`, from the opposite of light condensed spectra. -/
noncomputable abbrev internalHomTo (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    (condensedSpectra.{u} : SSet).op ⟶ condensedSpectra.{u} :=
  lift (𝟙 _) (const M) ≫ internalHom.{u}

/-- **The tensor-Hom adjunction.** The functor `- ⊗ N` is left adjoint to `Hom(N, -)`. -/
theorem nonempty_adjunction_internalHom (N : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (tensorRightFunctor N) : qCat.{u} ⟶ qCat.{u})
      (ObjectProperty.homMk (internalHomFrom N) : qCat.{u} ⟶ qCat.{u})) :=
  isRightAdjoint₂_internalHom.nonempty_adjunction N (exists_adjunction_tensorRightFunctor N)

/-- The functor `Hom(-, M)` has a left adjoint. -/
theorem exists_adjunction_internalHomTo (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    ∃ L : qCat.{u} ⟶ QCat.opposite qCat.{u}, Nonempty (Bicategory.Adjunction L
      (ObjectProperty.homMk (internalHomTo M) : QCat.opposite qCat.{u} ⟶ qCat.{u})) :=
  let ⟨L, h, _⟩ := isRightAdjoint₂_internalHom.exists_leftAdjoint
    exists_adjunction_tensorLeftFunctor M
  ⟨L, h⟩

/-- Precomposition with `Hom(α, M)` as seen from `X` is precomposition with `X ⊗ α` on maps to
`M`. The latter is expressed in the opposite of light condensed spectra. -/
theorem isEquivalenceFrom_internalHomTo_map_iff (M X : (condensedSpectra.{u} : SSet) _⦋0⦌)
    {N N' : (condensedSpectra.{u} : SSet).op _⦋0⦌} (α : Edge N N') :
    (α.map (internalHomTo M)).IsEquivalenceFrom X ↔
      (α.map (opFunctor.map (tensorLeftFunctor X))).IsEquivalenceFrom
        ((condensedSpectra.{u} : SSet).opObjEquiv.symm M) :=
  isRightAdjoint₂_internalHom.isEquivalenceFrom_map_iff exists_adjunction_tensorLeftFunctor M X α

/-- **Equivalences of internal Homs.** The map `Hom(α, M)` is an equivalence if and only if
precomposition with `X ⊗ α` is an equivalence on spaces of maps to `M` for every `X`. -/
theorem isEquivalence_internalHomTo_map_iff (M : (condensedSpectra.{u} : SSet) _⦋0⦌)
    {N N' : (condensedSpectra.{u} : SSet).op _⦋0⦌} (α : Edge N N') :
    (α.map (internalHomTo M)).IsEquivalence ↔ ∀ X : (condensedSpectra.{u} : SSet) _⦋0⦌,
      (α.map (opFunctor.map (tensorLeftFunctor X))).IsEquivalenceFrom
        ((condensedSpectra.{u} : SSet).opObjEquiv.symm M) := by
  simp_rw [← isEquivalenceFrom_internalHomTo_map_iff]
  exact ⟨fun h X ↦ h.isEquivalenceFrom X, fun h ↦
    Edge.isEquivalence_of_isEquivalenceFrom (h _) (h _)⟩

end LightProfinite.condensedSpectra

end
