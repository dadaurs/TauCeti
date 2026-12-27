/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Base change along spanning maps of invertible modules

A linear map between invertible modules over two different bases exhibits a
base change as soon as its image generates the target. For a semilinear map
we construct the corresponding equivalence without assuming a global algebra
structure on the target ring.
-/

public noncomputable section

open TensorProduct

namespace Module.Invertible

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [Module.Invertible R M] [Module.Invertible S N]

/-- A spanning linear map of invertible modules exhibits a base change. -/
theorem isBaseChange_of_span [Algebra R S] [Module R N] [IsScalarTower R S N]
    (g : M →ₗ[R] N) (h : Submodule.span S (Set.range g) = ⊤) : IsBaseChange S g := by
  have hs : Function.Surjective (g.liftBaseChange S) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
    exact h
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective _ (bijective_of_surjective hs))
    fun x ↦ by
      change g.liftBaseChange S (1 ⊗ₜ[R] x) = g x
      rw [LinearMap.liftBaseChange_tmul, one_smul]

variable {σ : R →+* S} (g : M →ₛₗ[σ] N) (h : Submodule.span S (Set.range g) = ⊤)

/-- Restrict the scalars of the target via the specified ring map. -/
@[expose] def restrictMap :
    letI := σ.toAlgebra
    letI := Module.restrictScalars R S N
    M →ₗ[R] N :=
  letI := σ.toAlgebra
  letI := Module.restrictScalars R S N
  { toFun := g
    map_add' := g.map_add
    map_smul' := fun r x ↦ g.map_smulₛₗ r x }

include h in
theorem isBaseChange_restrictMap :
    letI := σ.toAlgebra
    letI := Module.restrictScalars R S N
    letI := IsScalarTower.restrictScalars R S N
    IsBaseChange S (restrictMap g) := by
  let := σ.toAlgebra
  let := Module.restrictScalars R S N
  let := IsScalarTower.restrictScalars R S N
  exact isBaseChange_of_span _ h

/-- The canonical base change equivalence induced by a spanning semilinear map. -/
@[expose] def semilinearBaseChange (h : Submodule.span S (Set.range g) = ⊤) :
    letI := σ.toAlgebra
    S ⊗[R] M ≃ₗ[S] N :=
  letI := σ.toAlgebra
  letI := Module.restrictScalars R S N
  letI := IsScalarTower.restrictScalars R S N
  (isBaseChange_restrictMap g h).equiv

theorem semilinearBaseChange_tmul (s : S) (x : M) :
    letI := σ.toAlgebra
    semilinearBaseChange g h (s ⊗ₜ[R] x) = s • g x :=
  rfl

theorem semilinearBaseChange_symm_apply (x : M) :
    letI := σ.toAlgebra
    (semilinearBaseChange g h).symm (g x) = 1 ⊗ₜ[R] x := by
  let := σ.toAlgebra
  rw [LinearEquiv.symm_apply_eq, semilinearBaseChange_tmul, one_smul]

end Module.Invertible
