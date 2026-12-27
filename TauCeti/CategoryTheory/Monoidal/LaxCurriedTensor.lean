/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Whiskering

/-!
# The tensorator of a lax monoidal functor as a transformation of bifunctors

For a lax monoidal functor `F : C ⥤ D` the morphisms `F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)` are natural in both
variables. We record them as a natural transformation between functors `C ⥤ C ⥤ D`,
`CategoryTheory.Functor.LaxMonoidal.μNatTrans`.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The structure morphisms `F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)` of a lax monoidal functor, natural in both
variables. -/
@[expose, simps! app_app]
noncomputable def μNatTrans (F : C ⥤ D) [F.LaxMonoidal] :
    (((whiskeringLeft₂ D).obj F).obj F).obj (curriedTensor D) ⟶
      curriedTensor C ⋙ (whiskeringRight _ _ _).obj F where
  app X :=
    { app Y := μ F X Y
      naturality _ _ g := μ_natural_right F X g }
  naturality _ _ f := by
    ext Y
    exact μ_natural_left F f Y

end CategoryTheory.Functor.LaxMonoidal
