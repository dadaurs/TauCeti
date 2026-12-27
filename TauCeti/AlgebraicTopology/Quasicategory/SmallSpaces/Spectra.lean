/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.PointedObjects
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coslice
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumStable

/-!
# The stable quasicategory of spectra

The quasicategory of `w`-small spaces has all `w`-small limits, since it is presentable. Choosing a
terminal vertex, a point, gives the quasicategory `S_*` of pointed spaces, which has a zero object
and small limits. The quasicategory of *spectra* is the quasicategory `Sp(S_*)` of spectrum objects.
It is stable.

## Main definitions and results

* `SSet.smallSpaces.hasLimitsOfSize`: the quasicategory of small spaces has small limits.
* `SSet.pointedSpaces`: the quasicategory of pointed small spaces.
* `SSet.spectra`: the quasicategory of spectra.
* `SSet.spectra.isStable`: spectra form a stable quasicategory.

## References

* J. Lurie, *Higher Algebra*, Definition 1.4.3.1 and Corollary 1.4.2.17.
-/

public section

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

/-- The quasicategory of small spaces has small limits. -/
instance smallSpaces.hasLimitsOfSize : HasLimitsOfSize.{w, w + 1} smallSpaces.{w} := by
  -- Spaces are presheaves of spaces on the point.
  have hA : Limits.IsTerminal (Δ[0] : SSet.{w + 1}).op :=
    Limits.IsTerminal.isTerminalObj opFunctor (Δ[0] : SSet.{w + 1}) stdSimplex.isTerminalObj₀
  let e : 𝟙_ SSet.{w + 1} ≅ (Δ[0] : SSet.{w + 1}).op :=
    CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso hA
  have : Small.{w} (Σ n : ℕ, (Δ[0] : SSet.{w + 1}) _⦋n⦌) := inferInstance
  exact HasLimitsOfSize.of_iso.{w, w + 1} (C := presheaves (Δ[0] : SSet.{w + 1}))
    ((internalHom.mapIso e.op).app smallSpaces.{w} ≪≫ (unitNatIso.app _).symm)

/-- The point: a terminal vertex of the quasicategory of small spaces. -/
noncomputable def smallSpaces.point : smallSpaces.{w} _⦋0⦌ :=
  (HasLimitsOfSize.exists_isTerminalVertex.{w, w + 1} (C := smallSpaces.{w})).choose

/-- The chosen point is a terminal vertex. -/
lemma smallSpaces.isTerminalVertex_point : smallSpaces.{w}.IsTerminalVertex point :=
  (HasLimitsOfSize.exists_isTerminalVertex.{w, w + 1} (C := smallSpaces.{w})).choose_spec

/-- The quasicategory of pointed small spaces. -/
noncomputable abbrev pointedSpaces : SSet.{w + 1} := pointedObjects smallSpaces.point.{w}

/-- The quasicategory of pointed small spaces has a zero vertex. -/
theorem pointedSpaces.hasZeroVertex : pointedSpaces.{w}.HasZeroVertex :=
  pointedObjects.hasZeroVertex.{w, w + 1} smallSpaces.isTerminalVertex_point

instance pointedSpaces.hasLimitsOfSize : HasLimitsOfSize.{w, w + 1} pointedSpaces.{w} :=
  coslice.hasLimitsOfSize _

/-- The quasicategory of **spectra**: the spectrum objects of the quasicategory of pointed small
spaces. -/
noncomputable abbrev spectra : SSet.{w + 1} := spectrumObjects pointedSpaces.{w}

/-- **Spectra form a stable quasicategory.** -/
instance spectra.isStable : spectra.{w}.IsStable :=
  spectrumObjects.isStable pointedSpaces.hasZeroVertex fun q ↦
    HasLimitsOfSize.exists_isLimit_of_small.{w, w + 1} q

end SSet
