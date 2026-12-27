/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Range

/-!
# Scalar extension to an intermediate coefficient ring

If a semilinear map carries a basis to a basis over a larger ring, then extension to
any intermediate ring identifies the source with the intermediate span of its image.
This gives a comparison inside a common overmodule without requiring flatness of the
larger ring over the intermediate ring.
-/

public section

noncomputable section

open Module

universe u v

namespace ModuleCat.ExtendScalars

variable {R : Type v} {D B Y : Type u} [CommRing R] [CommRing D] [CommRing B]
  [AddCommGroup Y] [Module B Y] {M : ModuleCat.{u} R}
  (a : R →+* D) (r : D →+* B) (hr : Function.Injective r)
  {c : R →+* B} (hc : c = r.comp a) (l : M →ₛₗ[c] Y)
  {ι : Type*} (b : Basis ι R M) (hl : LinearIndependent B (l ∘ b))

private def intermediateMap :
    letI := Module.compHom Y r
    M →ₛₗ[a] Y :=
  letI := Module.compHom Y r
  { toFun := l
    map_add' := l.map_add
    map_smul' := fun z x ↦ by
      change l (z • x) = r (a z) • l x
      rw [map_smulₛₗ, RingHom.congr_fun hc z]
      rfl }

include hr hl in
private theorem intermediateMap_injective :
    letI := Module.compHom Y r
    Function.Injective
      ((extendScalarsHomEquivSemilinearMap a M (of D Y)).symm (intermediateMap a r hc l)).hom := by
  let := Module.compHom Y r
  let := r.toAlgebra
  have : IsScalarTower D B Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g := intermediateMap a r hc l
  let f := ((extendScalarsHomEquivSemilinearMap a M (of D Y)).symm g).hom
  have he : f ∘ (basis a b) = l ∘ b := by
    funext i
    rw [Function.comp_apply, basis_apply]
    exact extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul (N := of D Y) a g (b i)
  apply LinearMap.injective_of_linearIndependent (basis a b).span_eq
  rw [he]
  apply hl.restrict_scalars
  simpa only [Algebra.smul_def, mul_one] using
    (show Function.Injective (algebraMap D B) from hr)

/-- Base change to an intermediate ring, as a submodule of the common extension. -/
def spanRangeEquiv :
    letI := Module.compHom Y r
    ((extendScalars a).obj M) ≃ₗ[D] Submodule.span D (Set.range l) :=
  letI := Module.compHom Y r
  let g := intermediateMap a r hc l
  (LinearEquiv.ofInjective
    ((extendScalarsHomEquivSemilinearMap a M (of D Y)).symm g).hom
    (intermediateMap_injective a r hr hc l b hl)).trans
    (LinearEquiv.ofEq _ _ (range_extendScalarsHomEquivSemilinearMap_symm (N := of D Y) a g))

@[simp]
theorem spanRangeEquiv_oneTmul (x : M) :
    letI := Module.compHom Y r
    (spanRangeEquiv a r hr hc l b hl (oneTmul a M x) : Y) = l x := by
  let := Module.compHom Y r
  exact extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul (N := of D Y) a (intermediateMap a r hc l) x

end ModuleCat.ExtendScalars
