/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.QuasiIsoMod
public import TauCeti.AlgebraicTopology.CosimplicialObject.AdditiveFunctor

/-!
# Comparing alternating cochains by a special fibre

If a scalar acts injectively on the terms of two cosimplicial modules
derived complete along it, a map is a quasi-isomorphism on alternating
cochains exactly when it is so on their ordinary reductions. The reduced
complexes are computed over the quotient ring. We can also test at any
positive power of the scalar.
-/

public section

open AlgebraicTopology HomologicalComplex ModuleCat TauCeti
open scoped Simplicial

namespace CategoryTheory.CosimplicialObject

universe u v

variable {R : Type u} [CommRing R] {X Y : CosimplicialObject (ModuleCat.{max v u} R)}
  (f : X ⟶ Y)

local notation "C" => alternatingCofaceMapComplex

/-- Comparison after arbitrary scalar extension can be tested by first
changing coefficients in the cosimplicial diagram. -/
theorem quasiIso_extendScalars_iff {S : Type u} [CommRing S] (φ : R →+* S) :
    QuasiIso (((extendScalars φ).mapHomologicalComplex _).map ((C _).map f)) ↔
      QuasiIso ((C _).map (Functor.whiskerRight f (extendScalars φ))) := by
  change QuasiIso ((C _ ⋙ (extendScalars φ).mapHomologicalComplex _).map f) ↔ _
  rw [map_alternatingCofaceMapComplex]
  rfl

variable (r : R)
  (hX : ∀ i, IsDerivedComplete (Ideal.span {r}) (X.obj i))
  (hY : ∀ i, IsDerivedComplete (Ideal.span {r}) (Y.obj i))
  (hrX : ∀ i, IsSMulRegular (X.obj i) r) (hrY : ∀ i, IsSMulRegular (Y.obj i) r)

include hX hY hrX hrY

/-- Comparison on the special fibre detects comparison integrally. -/
theorem quasiIso_iff_extendScalars_quotient :
    QuasiIso ((C _).map f) ↔ QuasiIso ((C _).map
      (Functor.whiskerRight f (extendScalars (Ideal.Quotient.mk (Ideal.span {r}))))) :=
  (CochainComplex.quasiIso_iff_extendScalars_quotient r ((C _).map f)
    (fun i ↦ hX ⦋i⦌) (fun i ↦ hY ⦋i⦌) (fun i ↦ hrX ⦋i⦌) (fun i ↦ hrY ⦋i⦌)).trans
      (quasiIso_extendScalars_iff f _)

/-- The same criterion applies to every positive thickening of the special fibre. -/
theorem quasiIso_iff_extendScalars_quotient_pow (n : ℕ) :
    QuasiIso ((C _).map f) ↔ QuasiIso ((C _).map
      (Functor.whiskerRight f (extendScalars (Ideal.Quotient.mk (Ideal.span {r ^ (n + 1)}))))) := by
  have hle : Ideal.span {r ^ (n + 1)} ≤ Ideal.span {r} := by
    rw [Ideal.span_singleton_le_iff_mem, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  exact quasiIso_iff_extendScalars_quotient f _
    (fun i ↦ (hX i).of_le hle) (fun i ↦ (hY i).of_le hle)
    (fun i ↦ (hrX i).pow _) (fun i ↦ (hrY i).pow _)

end CategoryTheory.CosimplicialObject
