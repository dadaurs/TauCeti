/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module

/-!
# Big-site modules of pullbacks

Let `g : S' ⟶ S` be a morphism of schemes and `F` an `𝒪_S`-module, with big presheaf
`F^a : (T, h) ↦ Γ(T, h^* F)` (`AlgebraicGeometry.Scheme.Modules.bigPresheaf`). For an `S'`-scheme
`(T, h)` the canonical isomorphism `(h ≫ g)^* F ≅ h^* g^* F` identifies the value of `F^a` at the
`S`-scheme `(T, h ≫ g)` with the value of `(g^* F)^a` at `(T, h)`. This file shows that these
identifications commute with the restriction maps, that is, `(g^* F)^a` is the restriction of `F^a`
along `g`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE_pullbackComp_inv_app`: compatibility of
  `(h ≫ g)^* F ≅ h^* g^* F` with the restriction maps of local sections.

## References

* [The Stacks Project, Section 35.8](https://stacks.math.columbia.edu/tag/03DR), for the module
  `F^a` on the big site.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The isomorphisms `(h ≫ g)^* F ≅ h^* g^* F`, for `h : X ⟶ S'` and `g : S' ⟶ S`, commute with
restriction of local sections along a morphism `b` of `S'`-schemes: on the left this is restriction
for the `𝒪_S`-module `F`, on the right for the `𝒪_{S'}`-module `g^* F`. -/
theorem bigSectionsRestrictLE_pullbackComp_inv_app {S S' X X' : Scheme.{u}} (g : S' ⟶ S)
    (F : S.Modules) {h : X ⟶ S'} {h' : X' ⟶ S'} (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens)
    (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U) (s : Γ((pullback (h ≫ g)).obj F, U)) :
    bigSectionsRestrictLE ((pullback g).obj F) b w U U' hU
        (((pullbackComp h g).inv.app F).app U s) =
      ((pullbackComp h' g).inv.app F).app U'
        (bigSectionsRestrictLE F b (by rw [← w, Category.assoc]) U U' hU s) := by
  subst w
  have key : (pullback b).map ((pullbackComp h g).inv.app F) ≫
      (pullbackComp b h).hom.app ((pullback g).obj F) ≫ (pullbackCongr rfl).hom.app _ =
      ((pullbackComp b (h ≫ g)).hom.app F ≫ (pullbackCongr (Category.assoc b h g).symm).hom.app F) ≫
        (pullbackComp (b ≫ h) g).inv.app F := by
    rw [← cancel_epi ((pullbackComp b h).inv.app ((pullback g).obj F) ≫
      (pullback b).map ((pullbackComp h g).hom.app F))]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, pullbackCongr,
      eqToIso_refl]
    rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]
    simp
  rw [bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply, ← Hom.pullbackSectionsLE_naturality]
  exact congr($(key).app U' (b.pullbackSectionsLE _ U U' hU s))

end AlgebraicGeometry.Scheme.Modules
