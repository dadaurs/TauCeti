/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sections

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Gluing sections of `𝒪_X`-modules over affine opens

A section of an `𝒪_X`-module `M` over an open `U` is the same as a family of sections over the
affine opens contained in `U` which is compatible with restriction from an affine open to a smaller
one (`AlgebraicGeometry.Scheme.Modules.existsUnique_section_of_isAffineOpen`). No condition on the
intersections, which need not be affine, has to be checked. The case of the structure sheaf is
`AlgebraicGeometry.Scheme.existsUnique_gluing_affineOpens`.

## References

* [The Stacks Project, Tag 009H](https://stacks.math.columbia.edu/tag/009H), for sheaves on a basis
  of a topology.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Sections glue over affine opens.** A family of sections of `M` over the affine opens contained
in `U`, compatible with restriction between affine opens, comes from a unique section over `U`. -/
theorem existsUnique_section_of_isAffineOpen (M : X.Modules) (U : X.Opens)
    (b : ∀ V : X.Opens, IsAffineOpen V → V ≤ U → Γ(M, V))
    (hb : ∀ (V W : X.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hVU : V ≤ U)
      (hWV : W ≤ V),
      M.presheaf.map (homOfLE hWV).op (b V hV hVU) = b W hW (hWV.trans hVU)) :
    ∃! s : Γ(M, U), ∀ (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ U),
      M.presheaf.map (homOfLE hVU).op s = b V hV hVU := by
  let κ := {V : X.Opens // IsAffineOpen V ∧ V ≤ U}
  have hcover : U ≤ ⨆ V : κ, V.val := fun x hx ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨V, hV, hVU⟩, hxV⟩
  obtain ⟨s, hs, hs'⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
    (fun V : κ ↦ V.val) U (fun V ↦ homOfLE V.property.2) hcover
    (fun V ↦ b V.val V.property.1 V.property.2) fun V V' ↦
      sections_ext_of_isAffineOpen fun W hW hWV ↦ by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      exact (hb V.val W V.property.1 hW V.property.2 (hWV.trans inf_le_left)).trans
        (hb V'.val W V'.property.1 hW V'.property.2 (hWV.trans inf_le_right)).symm
  exact ⟨s, fun V hV hVU ↦ hs ⟨V, hV, hVU⟩, fun t ht ↦ hs' t fun V ↦ ht _ _ _⟩

end AlgebraicGeometry.Scheme.Modules
