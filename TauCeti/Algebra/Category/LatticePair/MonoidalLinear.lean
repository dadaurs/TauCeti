/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.Algebra.Category.LatticePair.Monoidal
public import TauCeti.Algebra.Category.LatticePair.Preadditive

/-!
# Bilinearity of the tensor product of lattice pairs

The faithful monoidal projection to the underlying modules detects the additivity
of tensor products in each variable. When `R → A → B` is a scalar tower, it also
detects `R`-linearity. In particular tensoring étale and de Rham lattice pairs is
linear over the p-adic integers and preserves finite biproducts.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.LatticePair

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B] [IsFractionRing A B]

instance : MonoidalPreadditive (LatticePair.{u} R A B) :=
  monoidalPreadditive_of_faithful forget

instance [Algebra R A] [IsScalarTower R A B] : MonoidalLinear R (LatticePair.{u} R A B) :=
  MonoidalLinear.ofFaithful R forget

end TauCeti.LatticePair
