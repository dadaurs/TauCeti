/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Over
public import TauCeti.CategoryTheory.Sites.DenseSubsite.ULiftHom
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Slices of the site of perfect schemes

Let `X` be a perfect quasi-compact quasi-separated scheme over `𝔽_p`, regarded as an object of the
category `ULiftHom (PerfectQCQSScheme p)` of such schemes with morphisms lifted to a larger
universe. For an object `Y` of the slice over `X`, the objects over `Y` are perfect schemes over the
scheme `Y`. The resulting functor to schemes over `Y`
(`AlgebraicGeometry.PerfectQCQSScheme.iteratedSliceToScheme`) preserves finite products, since fibre
products of perfect schemes are computed in schemes
(`AlgebraicGeometry.PerfectQCQSScheme.preservesFiniteProducts_iteratedSliceToScheme`). So it sends
the fibre powers of a morphism `T ⟶ Y`, which occur in its Čech complex, to the fibre powers of the
underlying morphism of schemes, up to isomorphism.
-/

public section

open CategoryTheory Limits

universe w u

namespace AlgebraicGeometry.PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime] {X : ULiftHom.{w} (PerfectQCQSScheme.{u} p)}

/-- For an object `Y` of the slice over `X` of the category of perfect quasi-compact quasi-separated
schemes, with lifted morphisms, the functor which regards an object over `Y` as a scheme over the
underlying scheme of `Y`. -/
@[expose, simps! obj_left obj_hom map_left]
def iteratedSliceToScheme (Y : Over X) : Over Y ⥤ Over (ULiftHom.down.obj Y.left).obj :=
  Y.iteratedSliceForward ⋙ Over.post (X := Y.left) (ULiftHom.down ⋙ (Scheme.isPerfectQCQS p).ι)

/-- The functor `iteratedSliceToScheme Y` preserves finite products: finite products over `Y` are
fibre products of perfect schemes, and these are computed in schemes. -/
instance preservesFiniteProducts_iteratedSliceToScheme (Y : Over X) :
    PreservesFiniteProducts (iteratedSliceToScheme Y) :=
  have : Y.iteratedSliceForward.IsEquivalence := Y.iteratedSliceEquiv.isEquivalence_functor
  comp_preservesFiniteProducts Y.iteratedSliceForward
    (Over.post (X := Y.left) (ULiftHom.down ⋙ (Scheme.isPerfectQCQS p).ι))

end AlgebraicGeometry.PerfectQCQSScheme
