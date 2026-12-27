/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Bijective
public import TauCeti.RingTheory.AdicCompletion.Extended
public import TauCeti.RingTheory.AdicCompletion.SemilinearMap

/-!
# Testing bijectivity of semilinear maps on completions

When the target ideal is extended, the semilinear map between completions
can be computed by restricting scalars and transporting along the canonical
change of ideal. In particular bijectivity can be tested before completing,
even for ideals that are not finitely generated.
-/

public noncomputable section

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {I : Ideal R} {J : Ideal S}

section

variable [Algebra R S] [Module R N] [IsScalarTower R S N]
  (f : M →ₛₗ[algebraMap R S] N) (g : M →ₗ[R] N) (h : ∀ x, f x = g x)

include h in
theorem mapSemilinear_eq_mapAlgebraMapLinearEquiv (x : AdicCompletion I M) :
    mapSemilinear (le_refl (I.map (algebraMap R S))) f x =
      mapAlgebraMapLinearEquiv I S N (map I g x) := by
  apply ext
  intro n
  rw [mapSemilinear_val, val_mapAlgebraMapLinearEquiv, map_val_apply]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← ha, LinearMap.reduceAtPower_mk, LinearMap.reduceModIdeal_apply, h]
  simp

include h in
theorem mapSemilinear_bijective_iff_map :
    Function.Bijective (mapSemilinear (le_refl (I.map (algebraMap R S))) f) ↔
      Function.Bijective (map I g) := by
  have e : ⇑(mapSemilinear (le_refl (I.map (algebraMap R S))) f) =
      (mapAlgebraMapLinearEquiv I S N) ∘ (map I g) :=
    funext (mapSemilinear_eq_mapAlgebraMapLinearEquiv f g h)
  rw [e, Function.Bijective.of_comp_iff' (mapAlgebraMapLinearEquiv I S N).bijective]

end

variable {σ : R →+* S} (h : I.map σ = J) (f : M →ₛₗ[σ] N)

/-- The completed map is bijective exactly when it is onto modulo the target ideal
and reflects divisibility by all powers of the two ideals. -/
theorem mapSemilinear_bijective_iff :
    Function.Bijective (mapSemilinear h.le f) ↔
      (∀ y : N, ∃ x : M, f x - y ∈ J • (⊤ : Submodule S N)) ∧
      ∀ n, (J ^ n • (⊤ : Submodule S N)).comap f ≤ I ^ n • ⊤ := by
  subst J
  let := σ.toAlgebra
  let := Module.compHom N σ
  let : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g : M →ₗ[R] N :=
    { toFun := f
      map_add' := map_add _
      map_smul' := fun r x ↦ f.map_smulₛₗ r x }
  rw [mapSemilinear_bijective_iff_map (S := S) f g (fun _ ↦ rfl), map_bijective_iff]
  have eq (K : Ideal R) (x : N) :
      x ∈ (K.map σ) • (⊤ : Submodule S N) ↔ x ∈ K • (⊤ : Submodule R N) := by
    change x ∈ Submodule.restrictScalars R
      (K.map (algebraMap R S) • (⊤ : Submodule S N)) ↔ _
    rw [Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]
  constructor
  · rintro ⟨hs, hi⟩
    constructor
    · intro y
      obtain ⟨x, hx⟩ := hs (Submodule.Quotient.mk y)
      exact ⟨x, (eq I _).mpr ((Submodule.Quotient.eq _).mp hx)⟩
    · intro n x hx
      rw [← Ideal.map_pow] at hx
      exact hi n ((eq _ _).mp hx)
  · rintro ⟨hs, hi⟩
    constructor
    · intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, (Submodule.Quotient.eq _).mpr ((eq I _).mp hx)⟩
    · intro n x hx
      apply hi n
      rw [← Ideal.map_pow]
      exact (eq _ _).mpr hx

end AdicCompletion
