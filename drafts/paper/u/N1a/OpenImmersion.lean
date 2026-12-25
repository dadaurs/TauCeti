/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Sections over the image of an open immersion

For an open immersion `g : X ⟶ Y` with image `V` and an `𝒪_Y`-module `M`, pulling back sections
identifies `Γ(M, V)` with the global sections of `g^* M`
(`AlgebraicGeometry.Scheme.Hom.bijective_pullbackSectionsLE_of_opensRange_eq`). This applies to the
open immersion `Spec Γ(Y, V) ⟶ Y` of an affine open `V`. The case of the inclusion `V ⟶ Y` is
`AlgebraicGeometry.Scheme.Modules.bijective_pullbackSectionsLE_ι`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- Pulling back sections along an open immersion `g : X ⟶ Y` with image `V` is a bijection
`Γ(M, V) → Γ(g^* M, ⊤)`. -/
theorem bijective_pullbackSectionsLE_of_opensRange_eq (g : X ⟶ Y) [IsOpenImmersion g]
    (M : Y.Modules) {V : Y.Opens} (hV : g.opensRange = V) (hg : ⊤ ≤ g ⁻¹ᵁ V) :
    Function.Bijective (g.pullbackSectionsLE M V ⊤ hg) := by
  have : IsIso (homOfLE hg) := homOfLE_isIso_of_eq _ (top_le_iff.mp hg).symm
  rw [funext (g.pullbackSectionsLE_apply M V ⊤ hg)]
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hg).op)).comp
      (g.bijective_pullbackSections_of_le_opensRange M V hV.ge)

end AlgebraicGeometry.Scheme.Hom
