/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Finite products in slice categories

In a category with pullbacks, products over an object `X` are fibre products over `X`, and
`X` itself is terminal over `X`. Hence `Over X` has finite products
(`CategoryTheory.Over.hasFiniteProducts_of_hasPullbacks`), and the functor
`Over.post F : Over X ⥤ Over (F.obj X)` induced by a functor `F` which preserves pullbacks
preserves finite products (`CategoryTheory.Over.preservesFiniteProducts_post`). It is not assumed
that `F` preserves finite products or the terminal object.

Mathlib's `CategoryTheory.Limits.PreservesLimitsOfShape.overPost` gives the preservation of limits
of shape `J` by `Over.post F` when `F` preserves limits of shape `WithTerminal J`. For finite
products this asks for finite wide pullbacks instead of pullbacks.
-/

public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Over

variable {C : Type u₁} [Category.{v₁} C]

/-- In a category with pullbacks, the slice categories have finite products. -/
theorem hasFiniteProducts_of_hasPullbacks [HasPullbacks C] (X : C) :
    HasFiniteProducts (Over X) :=
  have := ConstructProducts.over_binaryProduct_of_pullback (B := X)
  have := over_hasTerminal X
  hasFiniteProducts_of_has_binary_and_terminal

variable {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (X : C)

/-- The functor `Over.post F` preserves terminal objects, for every functor `F`: it sends `𝟙 X` to
`𝟙 (F.obj X)`. -/
instance preservesLimitsOfShape_pempty_post :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (Over.post (X := X) F) :=
  have : PreservesLimit (Functor.empty.{0} (Over X)) (Over.post (X := X) F) :=
    preservesLimit_of_preserves_limit_cone mkIdTerminal
      ((isLimitMapConeEmptyConeEquiv _ _).symm
        (mkIdTerminal.ofIso (Over.isoMk (Iso.refl _) (by simp))))
  preservesLimitsOfShape_pempty_of_preservesTerminal _

/-- If `F` preserves pullbacks, then the functor `Over.post F` between slice categories preserves
finite products. -/
instance preservesFiniteProducts_post [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan F] :
    PreservesFiniteProducts (Over.post (X := X) F) :=
  have := hasFiniteProducts_of_hasPullbacks X
  .of_preserves_binary_and_terminal _

end CategoryTheory.Over
