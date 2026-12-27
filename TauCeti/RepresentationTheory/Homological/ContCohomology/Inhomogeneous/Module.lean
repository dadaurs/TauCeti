/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ToOrdinary
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.ReadCochains

/-!
# Restriction for continuous modules

Bundle a continuous linear action as a topological representation, and
describe restriction on individual cochains in the first two degrees.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory TopRep

universe u

variable (k G M : Type u) [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module k M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul k M] [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G k M]

/-- Bundle a jointly continuous module as a topological representation. -/
@[expose] def ofContinuousModule : TopRep k G :=
  .of (ContRepresentation.ofMonoidHom
    { toFun g := ⟨Representation.ofDistribMulAction k G M g, continuous_const.smul continuous_id⟩
      map_one' := by ext m; exact one_smul G m
      map_mul' g h := by ext m; exact mul_smul g h m })

theorem ofContinuousModule_ρ_apply (g : G) (m : M) :
    (ofContinuousModule k G M).ρ g m = g • m := (rfl)

theorem continuous_ofContinuousModule_ρ :
    Continuous fun q : G × M ↦ (ofContinuousModule k G M).ρ q.1 q.2 :=
  (show Continuous fun q : G × M ↦ q.1 • q.2 from continuous_smul)

namespace ContCohomology

variable {k G M} [IsTopologicalGroup G] {D : Type u} [Group D] {A : Rep k D}
  (φ : D →* G) (e : M ≃ₗ[k] A) (he : ∀ g m, e (φ g • m) = A.ρ g (e m))

local notation "X" => ofContinuousModule k G M
local notation "hX" => continuous_ofContinuousModule_ρ k G M

/-- The ordinary restriction map for a jointly continuous module. -/
abbrev ordinaryRestriction :
    continuousInhomogeneousCochains X hX ⟶ groupCohomology.inhomogeneousCochains A :=
  toOrdinaryCochains X A φ e.toLinearMap he hX

theorem readCochain1_restriction (c : C(Fin 1 → G, M)) (g : D) :
    readCochain1 e.toAddEquiv ((ordinaryRestriction φ e he).f 1 c) g = c fun _ ↦ φ g := by
  rw [readCochain1_apply]
  exact (congrArg e.symm (toOrdinaryCochains_apply X A φ e.toLinearMap he hX 1 c
    (fun _ ↦ g))).trans (e.symm_apply_apply _)

theorem readCochain2_restriction (c : C(Fin 2 → G, M)) (g h : D) :
    readCochain2 e.toAddEquiv ((ordinaryRestriction φ e he).f 2 c) (g, h) =
      c ![φ g, φ h] := by
  rw [readCochain2_apply]
  refine (congrArg e.symm (toOrdinaryCochains_apply X A φ e.toLinearMap he hX 2 c
    ![g, h])).trans ?_
  change e.symm (e (c (φ ∘ ![g, h]))) = _
  rw [e.symm_apply_apply]
  exact congrArg c (by ext i; fin_cases i <;> rfl)

end ContCohomology

end TauCeti
