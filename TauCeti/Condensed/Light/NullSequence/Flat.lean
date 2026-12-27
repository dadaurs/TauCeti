/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Monoidal.KFlat
public import TauCeti.Condensed.Light.Monoidal
public import TauCeti.Condensed.Light.NullSequence.Basic

/-!
# Flatness of free light condensed modules and of the null-sequence module

The free light condensed module `R[S]` on a light profinite set `S` is flat: tensoring with it is an
exact functor on light condensed `R`-modules. The null-sequence module `TauCeti.nullSeq R` is a
retract of the free module on the convergent sequence, so it is flat too.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory LightCondensed

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- The free light condensed module on a light condensed set is flat. -/
instance preservesFiniteLimits_tensorLeft_free (S : LightCondSet.{u}) :
    PreservesFiniteLimits (tensorLeft ((free R).obj S)) :=
  Sheaf.preservesFiniteLimits_tensorLeft_composeAndSheafify_free_obj _ R S

/-- The null-sequence module is flat. -/
instance preservesFiniteLimits_tensorLeft_nullSeq :
    PreservesFiniteLimits (tensorLeft (nullSeq R)) :=
  (ObjectProperty.preservesFiniteLimits.inverseImage
    (curriedTensor (LightCondMod.{u} R))).prop_of_retract
      (reducedLightFreeRetract R (Under.mk inftyPoint.{u}))
      (preservesFiniteLimits_tensorLeft_free R _)

end TauCeti
