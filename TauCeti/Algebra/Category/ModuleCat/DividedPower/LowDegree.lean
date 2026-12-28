/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DividedPower.Basic
public import TauCeti.RingTheory.DividedPowerAlgebra.LowDegree

/-!
# The constant and identity divided power functors

The augmentation and the inverse of the linear generator give the natural
identifications in weights zero and one, respectively.
-/

public noncomputable section

universe u

open CategoryTheory DividedPowerAlgebra

namespace ModuleCat.dividedPower

variable (R : Type u) [CommRing R]

/-- The zeroth divided power functor is constant with value the ground ring. -/
def natIso₀ : functor.{u} R 0 ≅ (Functor.const _).obj (ModuleCat.of R R) :=
  NatIso.ofComponents (fun M ↦ (homogeneousZeroEquiv R M).toModuleIso) fun {M N} f ↦ by
    ext x
    change homogeneousZeroEquiv R N (mapHomogeneousSubmodule f.hom 0 x) =
      homogeneousZeroEquiv R M x
    erw [homogeneousZeroEquiv_apply, homogeneousZeroEquiv_apply,
      coe_mapHomogeneousSubmodule_apply, augmentation_map]
    rfl

/-- The first divided power functor is the identity. -/
def natIso₁ : functor.{u} R 1 ≅ 𝟭 _ :=
  (NatIso.ofComponents (F := 𝟭 _) (G := functor.{u} R 1)
    (fun M ↦ (homogeneousOneEquiv R M).symm.toModuleIso) fun {M N} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (homogeneousOneEquiv R N).symm (f x) =
        mapHomogeneousSubmodule f.hom 1 ((homogeneousOneEquiv R M).symm x)
      erw [homogeneousOneEquiv_symm_apply, homogeneousOneEquiv_symm_apply,
        mapHomogeneousSubmodule_dp]).symm

end ModuleCat.dividedPower
