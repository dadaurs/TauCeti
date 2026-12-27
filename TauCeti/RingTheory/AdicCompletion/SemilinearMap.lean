/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.SemilinearQuotient

/-!
# Semilinear functoriality of adic completion

A semilinear map over a homomorphism of pairs extends to a map of completions.
This is defined on the compatible families of residues, without a finiteness
hypothesis on either ideal. For a common base and ideal it recovers
`AdicCompletion.map`.
-/

public noncomputable section

namespace AdicCompletion

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module T P] {σ : R →+* S} {τ : S →+* T}
  {I : Ideal R} {J : Ideal S} {K : Ideal T}
  (h : I.map σ ≤ J) (k : J.map τ ≤ K)
  (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] P)

/-- The map of adic completions induced by a semilinear map. -/
@[expose] def mapSemilinear : AdicCompletion I M →ₛₗ[σ] AdicCompletion J N where
  toFun x := ⟨fun n ↦ f.reduceAtPower h n (x.val n), fun {m n} hmn ↦ by
    rw [f.transitionMap_reduceAtPower h n hmn, transitionMap_comp_eval_apply]⟩
  map_add' x y := ext fun n ↦ map_add (f.reduceAtPower h n) (x.val n) (y.val n)
  map_smul' a x := ext fun n ↦ map_smulₛₗ (f.reduceAtPower h n) a (x.val n)

theorem mapSemilinear_val (x : AdicCompletion I M) (n : ℕ) :
    (mapSemilinear h f x).val n = f.reduceAtPower h n (x.val n) := rfl

@[simp] theorem mapSemilinear_of (x : M) :
    mapSemilinear h f (of I M x) = of J N (f x) :=
  ext fun n ↦ f.reduceAtPower_mk h n x

theorem mapSemilinear_eq_map {L : Type*} [AddCommGroup L] [Module R L] (u : M →ₗ[R] L)
    (x : AdicCompletion I M) :
    mapSemilinear (Ideal.map_id I).le u x = map I u x := by
  apply ext
  intro n
  rw [mapSemilinear_val, map_val_apply]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← ha, LinearMap.reduceAtPower_mk, LinearMap.reduceModIdeal_apply]

@[simp] theorem mapSemilinear_id (x : AdicCompletion I M) :
    mapSemilinear (Ideal.map_id I).le (LinearMap.id (M := M)) x = x := by
  rw [mapSemilinear_eq_map, map_id]
  rfl

include h k in
theorem map_comp_le : I.map (τ.comp σ) ≤ K :=
  (Ideal.map_map σ τ).ge.trans ((Ideal.map_mono h).trans k)

theorem mapSemilinear_comp_apply (x : AdicCompletion I M) :
    letI : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    mapSemilinear (map_comp_le h k) (g.comp f) x =
      mapSemilinear k g (mapSemilinear h f x) := by
  let : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply ext
  intro n
  rw [mapSemilinear_val, mapSemilinear_val, mapSemilinear_val]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← ha, LinearMap.reduceAtPower_mk, LinearMap.reduceAtPower_mk,
    LinearMap.reduceAtPower_mk, LinearMap.comp_apply]

end AdicCompletion
