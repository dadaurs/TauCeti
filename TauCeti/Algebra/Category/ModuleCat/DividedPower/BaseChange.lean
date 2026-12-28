/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Category.ModuleCat.DividedPower.Basic
public import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange
import TauCeti.RingTheory.DividedPowerAlgebra.Basis

/-!
# Scalar extension and projectivity for divided powers

The homogeneous base change equivalences assemble into a natural isomorphism for every
ring map. To apply this comparison to projective resolutions, we also show that divided
powers preserve projectivity. The latter uses two retractions, first from a free module
and then onto the homogeneous piece of a graded algebra.
-/

public noncomputable section

open CategoryTheory DividedPowerAlgebra
open scoped TensorProduct ChangeOfRings

namespace DividedPowerAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Projective R M]

/-- The divided power algebra of a projective module is projective over the base. -/
instance instProjective : Module.Projective R (DividedPowerAlgebra R M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  refine .of_split (map R s).toLinearMap (map R (Finsupp.linearCombination R id)).toLinearMap ?_
  ext x
  change ((map R (Finsupp.linearCombination R id)).comp (map R s)) x = x
  rw [← map_comp, hs, map_id]
  rfl

/-- Each homogeneous piece is a direct summand, hence also projective. -/
instance instProjectiveHomogeneousSubmodule (n : ℕ) :
    Module.Projective R (homogeneousSubmodule (R := R) (M := M) n) :=
  .of_split _ _ (TauCeti.homogeneousProj_comp_subtype
    (homogeneousSubmodule (R := R) (M := M)) n)

end DividedPowerAlgebra

namespace RingHom

universe u₁ u₂ v

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (f : R →+* S)

/-- The `n`th divided power commutes with arbitrary scalar extension. -/
def extendScalarsDividedPowerIso (n : ℕ) (M : ModuleCat.{max u₁ v} R) :
    (ModuleCat.extendScalars f).obj (M.dividedPower n) ≅
      ((ModuleCat.extendScalars f).obj M).dividedPower n := by
  let _ := f.toAlgebra
  exact (baseChangeHomogeneousEquiv R M S n).toModuleIso

/-- The comparison carries `1 ⊗ γₙ(x)` to `γₙ(1 ⊗ x)`. -/
@[simp]
lemma extendScalarsDividedPowerIso_hom_one_tmul_dp (n : ℕ) (M : ModuleCat.{max u₁ v} R)
    (m : M) :
    (extendScalarsDividedPowerIso.{u₁, u₂, v} f n M).hom
      ((1 : S) ⊗ₜ[R,f] (⟨dp R n m, dp_mem_homogeneousSubmodule n m⟩ : M.dividedPower n)) =
        ⟨dp S n ((1 : S) ⊗ₜ[R,f] m), dp_mem_homogeneousSubmodule n _⟩ := by
  let _ := f.toAlgebra
  exact baseChangeHomogeneousEquiv_one_tmul_dp R M S n m

/-- Naturality of the base change comparison for divided powers. -/
@[reassoc]
lemma extendScalarsDividedPowerIso_hom_naturality (n : ℕ)
    {M N : ModuleCat.{max u₁ v} R} (g : M ⟶ N) :
    (ModuleCat.extendScalars f).map (ModuleCat.dividedPower.map g n) ≫
        (extendScalarsDividedPowerIso.{u₁, u₂, v} f n N).hom =
      (extendScalarsDividedPowerIso.{u₁, u₂, v} f n M).hom ≫
        ModuleCat.dividedPower.map ((ModuleCat.extendScalars f).map g) n := by
  let _ := f.toAlgebra
  apply ModuleCat.hom_ext
  exact (TauCeti.DividedPowerAlgebra.mapHomogeneousSubmodule_baseChange_comp_baseChangeHomogeneousEquiv
    R M S n g.hom).symm

/-- The natural isomorphism between scalar extension of the `n`th divided power and the
`n`th divided power after scalar extension. -/
@[expose, simps! hom_app inv_app]
def extendScalarsDividedPowerNatIso (n : ℕ) :
    ModuleCat.dividedPower.functor.{max u₁ v} R n ⋙
        ModuleCat.extendScalars.{u₁, u₂, max u₁ v} f ≅
      ModuleCat.extendScalars.{u₁, u₂, max u₁ v} f ⋙
        ModuleCat.dividedPower.functor.{max u₁ u₂ v} S n :=
  NatIso.ofComponents (extendScalarsDividedPowerIso.{u₁, u₂, v} f n)
    (fun g ↦ extendScalarsDividedPowerIso_hom_naturality.{u₁, u₂, v} f n g)

end RingHom
