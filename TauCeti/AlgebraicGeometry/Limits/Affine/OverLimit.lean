/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits

import Mathlib.CategoryTheory.WithTerminal.Cone

/-!
# Limits of affine schemes over an affine scheme

Let `S` be an affine scheme. A limit, in the category of schemes over `S`, of schemes which are
affine is affine (`AlgebraicGeometry.isAffine_left_of_isLimit`). Such a limit is the limit, in the
category of schemes, of the diagram enlarged by `S` and the structure morphisms, and a limit of
affine schemes is affine (`AlgebraicGeometry.Scheme.isAffine_of_isLimit`). This applies in
particular to products over `S`, for instance to the fibre powers of an affine scheme over `S`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A limit of affine schemes in the category of schemes over an affine scheme `S` is affine. -/
theorem isAffine_left_of_isLimit {J : Type*} [Category* J] {S : Scheme.{u}} [IsAffine S]
    {D : J ⥤ Over S} {c : Cone D} (hc : IsLimit c) (hD : ∀ j, IsAffine (D.obj j).left) :
    IsAffine c.pt.left :=
  have : ∀ j, IsAffine ((WithTerminal.liftFromOver.obj D).obj j)
    | .of j => hD j
    | .star => ‹_›
  Scheme.isAffine_of_isLimit _ (WithTerminal.isLimitEquiv.symm hc)

end AlgebraicGeometry
