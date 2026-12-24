/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Sheafify
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Vanishing of higher direct images, for modules and for abelian sheaves

Let `f : X ⟶ Y` be a morphism of schemes and `M` a sheaf of modules on `X`. The higher direct
images of `M` can be computed in sheaves of modules
(`AlgebraicGeometry.Scheme.Hom.higherDirectImage`) or, after forgetting the module structure, in
abelian sheaves (`CategoryTheory.Functor.sheafHigherDirectImage` for `V ↦ f⁻¹ V`). Both are the
sheafification of `V ↦ Hⁿ(f⁻¹ V, M)`, so one vanishes exactly when the other does
(`AlgebraicGeometry.Scheme.Hom.isZero_sheafHigherDirectImage_toSheaf_iff`). This transfers vanishing
statements about `f.higherDirectImage` to the theorems about abelian sheaves on a site, such as
Leray's acyclicity theorem.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.8.1.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The `n`-th higher direct image of the abelian sheaf underlying a sheaf of modules `M` vanishes
exactly when the `n`-th higher direct image of `M` as a sheaf of modules does. -/
theorem isZero_sheafHigherDirectImage_toSheaf_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) :
    IsZero (((Opens.map f.base).sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) n).obj ((toSheaf X).obj M)) ↔
        IsZero ((f.higherDirectImage n).obj M) := by
  refine (((Opens.map f.base).sheafHigherDirectImageObjIsoSheafify (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X) ((toSheaf X).obj M) n ≪≫
      (f.toSheafHigherDirectImageObjIsoSheafify M n).symm).isZero_iff).trans
        ⟨fun h ↦ ?_, (toSheaf Y).map_isZero⟩
  rw [IsZero.iff_id_eq_zero]
  exact (toSheaf Y).map_injective (h.eq_of_src _ _)

end AlgebraicGeometry.Scheme.Hom
