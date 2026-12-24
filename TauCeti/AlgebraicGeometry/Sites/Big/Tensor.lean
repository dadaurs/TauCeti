/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections

/-!
# Products of sections on the big site

Let `F` and `G` be `𝒪_S`-modules. For an `S`-scheme `(X, h)`, sections `s` of `h^* F` and `t` of
`h^* G` over an open of `X` have a product `s ⊗ t`, a section of `h^* F ⊗ h^* G ≅ h^* (F ⊗ G)`.
This file shows that the products commute with the restriction maps along morphisms of `S`-schemes,
so that they are a map of presheaves on the big site from the tensor product of the modules
`F^a : (X, h) ↦ Γ(X, h^* F)` and `G^a` to `(F ⊗ G)^a`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE_μ_app_tmulRight`: products of sections
  commute with the restriction maps of the big site.

## References

* [The Stacks Project, Section 35.8](https://stacks.math.columbia.edu/tag/03DR), for the module
  `F^a` on the big site.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The restriction maps of the big site along a morphism `b` of `S`-schemes carry the product
`s ⊗ t` of sections of `h^* F` and `h^* G`, as a section of `h^* (F ⊗ G)`, to the product of the
restrictions of `s` and `t`. -/
theorem bigSectionsRestrictLE_μ_app_tmulRight {S X X' : Scheme.{u}} (F G : S.Modules) {h : X ⟶ S}
    {h' : X' ⟶ S} (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens) (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U)
    (s : Γ((pullback h).obj F, U)) (t : Γ((pullback h).obj G, U)) :
    bigSectionsRestrictLE (F ⊗ G) b w U U' hU ((μ (pullback h) F G).app U (tmulRight _ t s)) =
      (μ (pullback h') F G).app U' (tmulRight _ (bigSectionsRestrictLE G b w U U' hU t)
        (bigSectionsRestrictLE F b w U U' hU s)) := by
  let c : pullback h ⋙ pullback b ⟶ pullback h' := (pullbackComp b h).hom ≫ (pullbackCongr w).hom
  -- The monoidal transformation `c : b^* h^* ⟶ h'^*` carries products to products.
  have hc : μ (pullback b) ((pullback h).obj F) ((pullback h).obj G) ≫
      (pullback b).map (μ (pullback h) F G) ≫ c.app (F ⊗ G) =
        (c.app F ⊗ₘ c.app G) ≫ μ (pullback h') F G := by
    simpa using NatTrans.IsMonoidal.tensor (τ := c) F G
  have hδ : b.pullbackSectionsLE _ U U' hU (tmulRight _ t s) =
      (μ (pullback b) ((pullback h).obj F) ((pullback h).obj G)).app U'
        (tmulRight _ (b.pullbackSectionsLE _ U U' hU t) (b.pullbackSectionsLE _ U U' hU s)) := by
    rw [← b.δ_app_pullbackSectionsLE_tmulRight, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
      Functor.Monoidal.δ_μ, Hom.id_app, ConcreteCategory.id_apply]
  rw [bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply,
    ← Hom.pullbackSectionsLE_naturality, hδ, ← whiskerLeft_app_tmulRight,
    ← whiskerRight_app_tmulRight]
  rw [tensorHom_def] at hc
  exact congr($(hc).app U' _)

end AlgebraicGeometry.Scheme.Modules
