/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Spectra
public import TauCeti.Condensed.Light.Hypersheaf

/-!
# Light condensed anima and light condensed spectra

*Light condensed anima* are the hypersheaves on light profinite sets with values in the quasicategory
of spaces, and *light condensed spectra* are those with values in the quasicategory of spectra. Light
condensed spectra form a stable quasicategory. Equivalently they are the spectrum objects of the
quasicategory of light condensed pointed spaces.

## Main definitions and results

* `LightProfinite.condensedAnima`: the quasicategory of light condensed anima.
* `LightProfinite.condensedSpectra`: the quasicategory of light condensed spectra.
* `LightProfinite.condensedSpectra.isStable`: light condensed spectra form a stable quasicategory.
* `LightProfinite.condensedSpectra.exists_iso_spectrumObjects`: light condensed spectra are the
  spectrum objects of light condensed pointed spaces.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24.
* J. Lurie, *Higher Algebra*, Section 1.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial SSet

namespace LightProfinite

/-- The quasicategory of **light condensed anima**: hypersheaves of small spaces on light profinite
sets. -/
noncomputable abbrev condensedAnima : SSet.{u + 1} := condensedObjects smallSpaces.{u}

/-- The quasicategory of **light condensed spectra**: hypersheaves of spectra on light profinite
sets. -/
noncomputable abbrev condensedSpectra : SSet.{u + 1} := condensedObjects spectra.{u}

namespace condensedSpectra

/-- **Light condensed spectra form a stable quasicategory.** -/
instance isStable : condensedSpectra.{u}.IsStable := condensedObjects.isStable

/-- Light condensed spectra are the spectrum objects of light condensed pointed spaces. -/
theorem exists_iso_spectrumObjects :
    ∃ e : (spectrumObjects (condensedObjects pointedSpaces.{u} : SSet) : SSet) ≅
        condensedSpectra.{u},
      e.hom ≫ (condensedObjects _).ι ≫ (ihom _).map (spectrumObjects pointedSpaces.{u}).ι =
        (spectrumObjects _).ι ≫ (ihom _).map (condensedObjects pointedSpaces.{u}).ι ≫
          (ihomCompIhomIso _ staircase).hom.app pointedSpaces.{u} :=
  have : HasLimitsOfSize.{0, u + 1} pointedSpaces.{u} := hasLimitsOfSize_shrink.{0, u, u + 1}
  condensedObjects.exists_iso_spectrumObjects pointedSpaces.hasZeroVertex

end condensedSpectra

end LightProfinite
