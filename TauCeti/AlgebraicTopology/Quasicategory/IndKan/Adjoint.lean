/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Reconstruction
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjointFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit

/-!
# Left adjoints obtained by extension from compact objects

For accessible quasicategories with `κ`-small colimits, the extension of a functor
on `κ`-compact objects is a left adjoint exactly when the original functor preserves
`κ`-small colimits. The criterion applies to any functor preserving compact objects
and `κ`-filtered colimits, without choosing an identification with an extension.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.5.1.9 and 5.5.7.10.
-/

public section

universe w u

open CategoryTheory

namespace SSet.QCat

variable {C D : QCat.{max w u}} {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ]
  [C.obj.HasCardinalSmallColimits κ] [IsCardinalAccessible D.obj κ]
  [D.obj.HasCardinalSmallColimits κ]

/-- Detect left adjoints by testing `κ`-small colimits on the compact parts. -/
theorem isLeftAdjoint_iff_compactPartMap (F : C ⟶ D)
    [PreservesCardinalFilteredColimits F.hom κ] (hF : PreservesCompactObjects F κ) :
    Bicategory.IsLeftAdjoint F ↔ PreservesCardinalSmallColimits (compactPartMap F hF).hom κ := by
  have e : (compactPartMap F hF).hom ≫ (D.obj.compactObjects κ).ι =
      (C.obj.compactObjects κ).ι ≫ F.hom := congr($(compactPartMap_ι F hF).hom)
  rw [← IsCardinalAccessible.preservesCardinalSmallColimits_comp_compactObjects_ι_iff, e]
  constructor
  · intro _
    have := (Bicategory.Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits.{w, u}
    infer_instance
  · intro _
    have := IsCardinalAccessible.isLocallySmall (C := D.obj) (κ := κ)
    obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_of_preservesCardinalSmallColimits (κ := κ) F
    exact Bicategory.IsLeftAdjoint.mk adj

/-- Extension from compact objects yields a left adjoint exactly for functors
preserving `κ`-small colimits. -/
theorem isLeftAdjoint_indMap_iff (f : compactPart C κ ⟶ compactPart D κ) :
    Bicategory.IsLeftAdjoint (indMap f) ↔ PreservesCardinalSmallColimits f.hom κ := by
  rw [isLeftAdjoint_iff_compactPartMap _ (preservesCompactObjects_indMap f), compactPartMap_indMap]

/-- Extension sends functors preserving `κ`-small colimits to functors preserving
all small colimits, and reflects this property. -/
theorem preservesColimitsOfSize_indMap_iff (f : compactPart C κ ⟶ compactPart D κ) :
    PreservesColimitsOfSize.{w, u} (indMap f).hom ↔ PreservesCardinalSmallColimits f.hom κ := by
  constructor
  · intro _
    have e : (C.obj.compactObjects κ).ι ≫ (indMap f).hom =
        f.hom ≫ (D.obj.compactObjects κ).ι := congr($(compactPartι_indMap f).hom)
    rw [← IsCardinalAccessible.preservesCardinalSmallColimits_comp_compactObjects_ι_iff, ← e]
    infer_instance
  · intro h
    have := (isLeftAdjoint_indMap_iff f).2 h
    exact (Bicategory.Adjunction.ofIsLeftAdjoint (indMap f)).leftAdjoint_preservesColimits

end SSet.QCat
