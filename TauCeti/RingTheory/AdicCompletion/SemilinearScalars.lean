/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.SemilinearMap
public import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Semilinearity over completed coefficient rings

The completion of a semilinear map over a map of algebras is semilinear
over the induced map of completed algebras. The coefficient map may
implement a change of base or a Frobenius lift.
-/

public noncomputable section

namespace AdicCompletion

variable {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] {I : Ideal R} {J : Ideal S}
  (σ : R →ₐ[K] S) (h : I ≤ J.comap σ)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (f : M →ₛₗ[σ.toRingHom] N)

local notation "H" => (Ideal.map_le_iff_le_comap.mpr h : I.map σ.toRingHom ≤ J)

/-- Compatibility with multiplication by completed scalars. -/
theorem mapSemilinear_smul (r : AdicCompletion I R) (x : AdicCompletion I M) :
    mapSemilinear (H) f (r • x) = mapₐ σ h r • mapSemilinear (H) f x := by
  apply ext
  intro n
  change (mapSemilinear (H) f (r • x)).val n =
    (mapₐ σ h r).val n • (mapSemilinear (H) f x).val n
  rw [mapSemilinear_val, mapSemilinear_val, val_smul_eq_evalₐ_smul, evalₐ_mapₐ]
  change f.reduceAtPower (H) n (r.val n • x.val n) = _
  rw [val_smul_eq_evalₐ_smul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n r)
  rw [← ha, Ideal.quotientMap_mk]
  exact map_smulₛₗ (f.reduceAtPower (H) n) a (x.val n)

/-- Bundle the map on completions over the completed coefficient homomorphism. -/
@[expose] def mapOverCompletion :
    AdicCompletion I M →ₛₗ[(mapₐ σ h).toRingHom] AdicCompletion J N where
  toFun := mapSemilinear (H) f
  map_add' := map_add _
  map_smul' := mapSemilinear_smul σ h f

theorem mapOverCompletion_apply (x : AdicCompletion I M) :
    mapOverCompletion σ h f x = mapSemilinear (H) f x := rfl

@[simp] theorem mapOverCompletion_of (x : M) :
    mapOverCompletion σ h f (of I M x) = of J N (f x) :=
  mapSemilinear_of (H) f x

end AdicCompletion
