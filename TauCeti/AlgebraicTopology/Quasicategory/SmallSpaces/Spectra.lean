/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.PointedObjects
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumPresentable
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumStable

/-!
# The stable quasicategory of spectra

The quasicategory of `w`-small spaces is presentable and has all `w`-small limits. Hence the
quasicategory `S_*` of pointed spaces is presentable and has a zero object and small limits. The
quasicategory of *spectra* is the quasicategory `Sp(S_*)` of spectrum objects. It is stable and
presentable.

## Main definitions and results

* `SSet.smallSpaces.isPresentable`, `SSet.smallSpaces.hasLimitsOfSize`: the quasicategory of small
  spaces is presentable and has small limits.
* `SSet.pointedSpaces`: the quasicategory of pointed small spaces.
* `SSet.spectra`: the quasicategory of spectra.
* `SSet.spectra.isStable`: spectra form a stable quasicategory.
* `SSet.spectra.isPresentable`: the quasicategory of spectra is presentable.

## References

* J. Lurie, *Higher Algebra*, Definition 1.4.3.1, Corollary 1.4.2.17 and Proposition 1.4.4.4.
-/

public section

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

/-- The quasicategory of small spaces is presentable. -/
instance smallSpaces.isPresentable : IsPresentable.{w, w + 1} smallSpaces.{w} := by
  -- Spaces are presheaves of spaces on the point.
  have hA : Limits.IsTerminal (Δ[0] : SSet.{w + 1}).op :=
    Limits.IsTerminal.isTerminalObj opFunctor (Δ[0] : SSet.{w + 1}) stdSimplex.isTerminalObj₀
  let e : 𝟙_ SSet.{w + 1} ≅ (Δ[0] : SSet.{w + 1}).op :=
    CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso hA
  have : Small.{w} (Σ n : ℕ, (Δ[0] : SSet.{w + 1}) _⦋n⦌) := inferInstance
  let i : (⟨presheaves Δ[0], inferInstance⟩ : QCat.{w + 1}) ≅ ⟨smallSpaces.{w}, inferInstance⟩ :=
    ObjectProperty.isoMk _ ((internalHom.mapIso e.op).app smallSpaces.{w} ≪≫
      (unitNatIso.app _).symm)
  exact (QCat.IsCategoricalEquivalence.of_isIso i.hom).isPresentable

/-- The quasicategory of small spaces has small limits. -/
instance smallSpaces.hasLimitsOfSize : HasLimitsOfSize.{w, w + 1} smallSpaces.{w} :=
  IsPresentable.hasLimitsOfSize _

/-- The quasicategory of pointed small spaces. -/
noncomputable abbrev pointedSpaces : SSet.{w + 1} := pointedObjects smallSpaces.{w}

/-- The quasicategory of pointed small spaces has a zero vertex. -/
theorem pointedSpaces.hasZeroVertex : pointedSpaces.{w}.HasZeroVertex := by
  obtain ⟨x, hx⟩ := HasLimitsOfSize.exists_isTerminalVertex.{w, w + 1} (C := smallSpaces.{w})
  exact pointedObjects.hasZeroVertex hx

/-- The quasicategory of **spectra**: the spectrum objects of the quasicategory of pointed small
spaces. -/
noncomputable abbrev spectra : SSet.{w + 1} := spectrumObjects pointedSpaces.{w}

/-- **Spectra form a stable quasicategory.** -/
instance spectra.isStable : spectra.{w}.IsStable :=
  spectrumObjects.isStable pointedSpaces.hasZeroVertex fun q ↦
    HasLimitsOfSize.exists_isLimit_of_small.{w, w + 1} q

/-- **The quasicategory of spectra is presentable.** -/
instance spectra.isPresentable : IsPresentable.{w, w + 1} spectra.{w} :=
  spectrumObjects.isPresentable pointedSpaces.hasZeroVertex

end SSet
