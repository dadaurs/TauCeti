/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

/-!
# Maps from an adic basis into derived complete modules

For a finitely generated ideal, a linear map between derived complete
modules is determined by its values on any topological basis of the source.
This follows from derived Nakayama on the image of the difference. No
Hausdorff condition on the target is needed. In particular one can check
containment in a derived complete submodule on basis elements.
-/

public section

namespace TauCeti.AdicBasis

open Submodule

variable {A M N ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {I : Ideal A} (c : AdicBasis ι I M)
  (hI : I.FG) (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N)

include c hI hM hN

/-- Vanishing on an adic basis implies vanishing, even for a target which
is only derived complete. -/
theorem linearMap_eq_zero_of_isDerivedComplete (f : M →ₗ[A] N)
    (hf : ∀ i, f (c.b i) = 0) : f = 0 := by
  have ht : I • (⊤ : Submodule A (LinearMap.range f)) = ⊤ := by
    apply top_unique
    rintro ⟨_, x, rfl⟩ _
    let P := I • (⊤ : Submodule A (LinearMap.range f))
    change f.rangeRestrict x ∈ P
    have h : I ^ 1 • (⊤ : Submodule A M) ≤ P.comap f.rangeRestrict := by
      rw [pow_one]
      exact smul_top_le_comap_smul_top I _
    refine c.mem_of_coord h fun i ↦ ?_
    have hz : f.rangeRestrict (c.b i) = 0 := Subtype.ext (hf i)
    rw [mem_comap, map_smul, hz, smul_zero]
    exact zero_mem _
  have := (hM.range hN f).subsingleton_of_smul_top_eq_top hI ht
  exact LinearMap.ext fun x ↦ congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 0)

/-- Extensionality for linear maps to derived complete modules. -/
theorem linearMap_ext_of_isDerivedComplete {f g : M →ₗ[A] N}
    (h : ∀ i, f (c.b i) = g (c.b i)) : f = g :=
  sub_eq_zero.mp (c.linearMap_eq_zero_of_isDerivedComplete hI hM hN (f - g)
    fun i ↦ sub_eq_zero.mpr (h i))

/-- It suffices to test containment of an image in a derived complete
submodule on the topological basis. -/
theorem range_le_of_isDerivedComplete (f : M →ₗ[A] N)
    {P : Submodule A N} (hP : IsDerivedComplete I P)
    (hf : ∀ i, f (c.b i) ∈ P) : LinearMap.range f ≤ P := by
  have h := hP.quotient_range hN P.subtype
  rw [range_subtype] at h
  have hz := c.linearMap_eq_zero_of_isDerivedComplete hI hM h (P.mkQ.comp f)
    (fun i ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hf i))
  rintro _ ⟨x, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hz x)

end TauCeti.AdicBasis
