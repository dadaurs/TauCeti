/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.RingHom.FinitePresentation
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod

/-!
# The closed subscheme on which a natural number vanishes

Let `n` be a natural number and `Y` a scheme. The base change `Y × Spec ℤ/n ⟶ Y` of the closed
immersion `Spec ℤ/n ⟶ Spec ℤ` is a closed immersion locally of finite presentation, and a morphism
`X ⟶ Y` factors through it if and only if `n` vanishes on `X`. This reduces statements about
morphisms from schemes over `𝔽_p` to an arbitrary scheme `Y` to the case that `Y` is itself a scheme
over `𝔽_p`.

## Main results

* `AlgebraicGeometry.Scheme.exists_isClosedImmersion_natCast_eq_zero`: the existence of the closed
  subscheme on which `n` vanishes, with its universal property.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- **The closed subscheme on which `n` vanishes.** For every scheme `Y` there is a closed immersion
`i : Y' ⟶ Y` locally of finite presentation such that `n` vanishes on `Y'` and every morphism to `Y`
from a scheme on which `n` vanishes factors through `i`. The factorization is unique, since `i` is a
monomorphism. -/
theorem exists_isClosedImmersion_natCast_eq_zero (Y : Scheme.{u}) (n : ℕ) :
    ∃ (Y' : Scheme.{u}) (i : Y' ⟶ Y), IsClosedImmersion i ∧ LocallyOfFinitePresentation i ∧
      (n : Γ(Y', ⊤)) = 0 ∧
        ∀ ⦃X : Scheme.{u}⦄ (f : X ⟶ Y), (n : Γ(X, ⊤)) = 0 → ∃ f' : X ⟶ Y', f' ≫ i = f := by
  let R : CommRingCat.{u} := .of (ULift.{u} (ZMod n))
  let ρ : CommRingCat.of (ULift.{u} ℤ) ⟶ R :=
    CommRingCat.ofHom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
  have hρ : Function.Surjective ρ.hom := fun x ↦
    ⟨⟨x.down.cast⟩, congrArg ULift.up (ZMod.intCast_zmod_cast x.down)⟩
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsClosedImmersion (Spec.map ρ) := .spec_of_surjective ρ hρ
  have : LocallyOfFinitePresentation (Spec.map ρ) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 <|
      RingHom.FinitePresentation.of_finiteType.1 (.of_surjective _ hρ)
  have hR : (n : Γ(Spec R, ⊤)) = 0 := by
    rw [← map_natCast (ΓSpecIso R).inv.hom, show (n : R) = 0 from ULift.down_injective (by simp),
      map_zero]
  exact ⟨pullback (specULiftZIsTerminal.from Y) (Spec.map ρ), pullback.fst _ _, inferInstance,
    inferInstance, natCast_eq_zero_of_hom (pullback.snd _ _) hR, fun X f hX ↦
      ⟨pullback.lift f (X.toSpecZMod hX) (specULiftZIsTerminal.hom_ext _ _),
        pullback.lift_fst _ _ _⟩⟩

end AlgebraicGeometry.Scheme
