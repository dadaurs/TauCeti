/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Connected
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cone

/-!
# The graph of a morphism to a limit, over the stages

Let `c` be a cone over a diagram `E : J ⥤ C` and let `f : X ⟶ c.pt`. Over every member `E j` the
graph of `f` is a morphism `X ⟶ X ×_{E j} c.pt`, and these form a cone over the diagram
`j ↦ X ×_{E j} c.pt`. If `c` is a limit cone and `J` is connected, this cone is a limit cone: the
fibre products over the stages converge to `X ×_{c.pt} c.pt = X`. For a cofiltered diagram of
schemes with affine transition maps, this writes `X` as a limit of schemes that arise by base change
from the stages `E j`.

## Main declarations

* `CategoryTheory.Limits.Cone.graphDiagram`: the diagram `j ↦ X ×_{E j} c.pt`.
* `CategoryTheory.Limits.Cone.graphCone`: the cone of the graphs of `f`.
* `CategoryTheory.Limits.Cone.isLimitGraphCone`: it is a limit cone if `c` is one.
-/

public section

open CategoryTheory Limits

universe w w' u v

namespace CategoryTheory.Limits.Cone

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {J : Type w} [Category.{w'} J]
  {E : J ⥤ C} (c : Cone E) {X : C} (f : X ⟶ c.pt)

/-- For a cone `c` over `E` and a morphism `f : X ⟶ c.pt`, the diagram `j ↦ X ×_{E j} c.pt`, the
fibre products being formed over the members of `E`. -/
@[expose, simps, implicit_reducible]
noncomputable def graphDiagram : J ⥤ C where
  obj j := pullback (f ≫ c.π.app j) (c.π.app j)
  map {i j} h := pullback.map _ _ _ _ (𝟙 X) (𝟙 c.pt) (E.map h) (by simp) (by simp)
  map_id j := by ext <;> simp
  map_comp h h' := by ext <;> simp

/-- The graph `X ⟶ X ×_{E j} c.pt` of `f : X ⟶ c.pt` over every member of `E`, as a cone with
point `X` over the diagram `CategoryTheory.Limits.Cone.graphDiagram`. -/
@[expose, simps, implicit_reducible]
noncomputable def graphCone : Cone (c.graphDiagram f) where
  pt := X
  π :=
    { app j := pullback.lift (𝟙 X) f (by simp)
      naturality i j h := by apply pullback.hom_ext <;> simp }

/-- **An object over a limit is the limit of its fibre products with the limit over the stages.**
If `c` is a limit cone over a connected diagram `E` and `f : X ⟶ c.pt`, then `X` is the limit of
the fibre products `X ×_{E j} c.pt`, through the graphs of `f`. -/
noncomputable def isLimitGraphCone [IsConnected J] (hc : IsLimit c) :
    IsLimit (c.graphCone f) :=
  isLimitOfIsPullback (P := c.graphDiagram f) (cS := c)
    (cX := constCone J X) (cY := constCone J c.pt)
    (X := (Functor.const J).obj X) (Y := (Functor.const J).obj c.pt)
    (p₁ := { app j := pullback.fst _ _ }) (p₂ := { app j := pullback.snd _ _ })
    (f := (Functor.const J).map f ≫ c.π) (g := c.π)
    (p₁c := 𝟙 X) (p₂c := f) (fc := f) (gc := 𝟙 _)
    (fun j ↦ IsPullback.of_hasPullback _ _) (IsPullback.id_horiz f)
    (by simp) (by simp) (by simp) (by simp)
    (isLimitConstCone J X) (isLimitConstCone J c.pt) hc

end CategoryTheory.Limits.Cone
