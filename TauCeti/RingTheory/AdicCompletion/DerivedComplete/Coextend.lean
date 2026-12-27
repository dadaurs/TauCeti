/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeH0
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Derived completeness under coextension

For a continuous endomorphism inducing the same adic topology on
the source and the target, coextension of scalars preserves derived
completeness. The action on the coextended module is precomposition
by multiplication, so the comparison uses the action on linear maps
after restriction of scalars.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w u

namespace TauCeti.IsDerivedComplete

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

/-- Restrict a complete module along a continuous ring map. -/
theorem restrict (f : A →+* B) (hf : I.map f ≤ J) {Z : ModuleCat.{u} B}
    (h : IsDerivedComplete J Z) :
    IsDerivedComplete I ((ModuleCat.restrictScalars f).obj Z) := by
  refine isDerivedComplete_iff.mpr fun r hr ↦ ?_
  have he : ⇑(telescope ((ModuleCat.restrictScalars f).obj Z) r) = ⇑(telescope Z (f r)) := by
    funext x n
    rw [telescope_apply]
    exact (telescope_apply (f r) (show ℕ → Z from x) n).symm
  rw [he]
  exact h.bijective (hf (Ideal.mem_map_of_mem _ hr))

/-- Coextension of scalars is complete for the extended ideal. -/
theorem coextend (f : A →+* B) {Z : ModuleCat.{u} A} (h : IsDerivedComplete I Z) :
    IsDerivedComplete (I.map f) ((ModuleCat.coextendScalars f).obj Z) := by
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let W := (ModuleCat.coextendScalars f).obj Z
  have hc : IsDerivedComplete I (N →ₗ[A] Z) := h.linearMap
  rw [Ideal.map, isDerivedComplete_span_iff]
  rintro _ ⟨r, hr, rfl⟩
  have he : ⇑(telescope W (f r)) = ⇑(telescope (N →ₗ[A] Z) r) := by
    funext x n
    erw [telescope_apply, telescope_apply]
    apply congrArg ((x n) - ·)
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro b
    change (x (n + 1)) ((show B from b) * f r) = r • (x (n + 1)) b
    rw [mul_comm]
    exact map_smul (ModuleCat.CoextendScalars.equiv f Z (x (n + 1))) r b
  change Function.Bijective (telescope W (f r))
  rw [he]
  exact hc.bijective hr

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- Coextension also works for any ideal contained in the radical of the extension. -/
theorem coextend_of_le_radical (f : A →+* B) (hf : J ≤ (I.map f).radical)
    {Z : ModuleCat.{u} A} (h : IsDerivedComplete I Z) :
    IsDerivedComplete J ((ModuleCat.coextendScalars f).obj Z) := by
  apply IsDerivedComplete.of_le _ hf
  rw [← derivedComplete_singleFunctor_iff (N := (ModuleCat.coextendScalars f).obj Z) (m := 0),
    derivedComplete_radical_iff, derivedComplete_singleFunctor_iff]
  exact coextend f h

end TauCeti.IsDerivedComplete
