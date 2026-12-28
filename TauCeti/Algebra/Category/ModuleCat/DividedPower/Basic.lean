/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.RingTheory.DividedPowerAlgebra.Homogeneous

/-!
# Divided powers as functors on modules

For a commutative ring `R`, the degree-`n` piece of the divided power algebra defines
a functor on all `R`-modules. Its functoriality uses the maps on the homogeneous
pieces, so no flatness or invertibility of factorials is required.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory DividedPowerAlgebra

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The module of homogeneous divided powers of degree `n`. -/
abbrev dividedPower (M : ModuleCat.{v} R) (n : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (homogeneousSubmodule (R := R) (M := M) n)

namespace dividedPower

/-- The morphism on divided powers induced by a module homomorphism. -/
def map {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℕ) :
    M.dividedPower n ⟶ N.dividedPower n :=
  ofHom (mapHomogeneousSubmodule f.hom n)

@[simp]
lemma map_dp {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℕ) (x : M) :
    map f n ⟨dp R n x, dp_mem_homogeneousSubmodule n x⟩ =
      ⟨dp R n (f x), dp_mem_homogeneousSubmodule n (f x)⟩ :=
  mapHomogeneousSubmodule_dp f.hom n x

variable (R) in
/-- The `n`th divided power functor on modules. -/
@[simps]
def functor (n : ℕ) : ModuleCat.{v} R ⥤ ModuleCat.{max u v} R where
  obj M := M.dividedPower n
  map f := map f n
  map_id _ := ModuleCat.hom_ext (mapHomogeneousSubmodule_id n)
  map_comp f g := ModuleCat.hom_ext (mapHomogeneousSubmodule_comp f.hom g.hom n).symm

end dividedPower

end ModuleCat
