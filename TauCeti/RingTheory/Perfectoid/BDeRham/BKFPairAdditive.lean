/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Preadditive
public import TauCeti.Algebra.Category.LatticePair.Preadditive
public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFPair

/-!
# Additivity of the integral lattice-pair comparison

Addition on the underlying étale realizations determines addition on morphisms of pairs.
-/

public section

open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct
open Ideal (span)

universe u

namespace TauCeti.Perfectoid

open CategoryTheory BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})

instance additive_bkfPairFunctor : (bkfPairFunctor hε hker).Additive where
  map_add {M N} f g := by
    apply LatticePair.hom_ext
    let a := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p a hε
    let hj := xiTildeWittMap_frobenius p a hε
    exact congrArg ModuleCat.Hom.hom
      ((etaleRealization j hj).map_add (f := f.hom) (g := g.hom))

end TauCeti.Perfectoid
