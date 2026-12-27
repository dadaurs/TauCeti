/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeH0

/-!
# Completed scalar extension squares of rings

A square is tested on the underlying module of the new base
ring. The ordinary universal property against all derived complete
modules is equivalent to a comparison on H⁰. These lemmas also supply
elementwise extension and uniqueness principles.
-/

public noncomputable section

open CategoryTheory DerivedCategory

universe w w' u

namespace TauCeti

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {k : R →+* S} {f : A →+* B}

/-- A ring considered as a module by restriction of scalars. -/
abbrev viaRing (i : R →+* A) :=
  (ModuleCat.restrictScalars i).obj (ModuleCat.of A A)

/-- The ordinary linear map for a commuting square of rings. -/
@[expose] def squareLinear (h : f.comp i = j.comp k) :
    viaRing k ⟶ (ModuleCat.restrictScalars i).obj (viaRing f) :=
  ModuleCat.ofHom (X := viaRing k) (Y := (ModuleCat.restrictScalars i).obj (viaRing f))
    { toFun := j
      map_add' := map_add j
      map_smul' := fun r s ↦ (map_mul j (k r) s).trans
        (congrArg (· * j s) (RingHom.congr_fun h r).symm) }

/-- The universal property of the completed scalar extension of `S` along
`R → A`, with `B` given its `A`-module structure via `f`. -/
@[expose] def IsCompleteSquare (I : Ideal A) (h : f.comp i = j.comp k) : Prop :=
  IsCompleteExtension i I (squareLinear h)

namespace IsCompleteSquare

variable {I : Ideal A} {h : f.comp i = j.comp k} (hs : IsCompleteSquare I h)
  {Z : ModuleCat.{u} A} (hz : IsDerivedComplete I Z)

include hs hz in
/-- Equality of maps into a complete module can be checked on the other base ring. -/
theorem ext (u v : viaRing f →ₗ[A] Z) (he : ∀ s : S, u (j s) = v (j s)) : u = v := by
  have hb : IsCompleteExtension i I (squareLinear h) := hs
  have hh : ModuleCat.ofHom u = ModuleCat.ofHom v :=
    (hb Z hz).injective (by ext s; exact he s)
  exact congrArg ModuleCat.Hom.hom hh

include hs hz in
/-- Extend an additive map which respects scalars from the old base. -/
theorem lift (l : S →+ Z) (hl : ∀ r s, l (k r * s) = i r • l s) :
    ∃ u : viaRing f →ₗ[A] Z, ∀ s : S, u (j s) = l s := by
  let g : viaRing k ⟶ (ModuleCat.restrictScalars i).obj Z :=
    ModuleCat.ofHom (X := viaRing k) (Y := (ModuleCat.restrictScalars i).obj Z)
      { toFun := l
        map_add' := map_add l
        map_smul' := hl }
  have hb : IsCompleteExtension i I (squareLinear h) := hs
  obtain ⟨u, hu⟩ := (hb Z hz).surjective g
  exact ⟨u.hom, fun s ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hu) s⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- A derived completed tensor square supplies the universal property, already
when its comparison is invertible in degree zero. -/
theorem iff_isIso_homology (hI : I.FG) (hb : IsDerivedComplete I (viaRing f)) :
    IsCompleteSquare I h ↔ IsIso ((homologyFunctor (ModuleCat A) 0).map
      (derivedCompletedLift i hI hb (squareLinear h))) :=
  (isIso_homology_derivedCompletedLift_iff i hI hb (squareLinear h)).symm

end IsCompleteSquare

end TauCeti
