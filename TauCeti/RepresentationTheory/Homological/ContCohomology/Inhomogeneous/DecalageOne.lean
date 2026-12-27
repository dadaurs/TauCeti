/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageCycles
public import TauCeti.NumberTheory.Padics.PadicInt.ToComplete

/-!
# Degree one of décalage for p-adic lattices

For trivial coefficients over a p-complete ring, evaluation on the coordinate
generators gives a linear isomorphism in degree one. The representing cochain
is obtained using the canonical map from the p-adic integers to the ring.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Multiplicative HomologicalComplex

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R]
  {X : TopRep R (Multiplicative (ι → ℤ_[p]))}
  (hX : Continuous fun q : Multiplicative (ι → ℤ_[p]) × X.V ↦ X.ρ q.1 q.2)
  (ht : ∀ g x, X.ρ g x = x)

local notation "K" => continuousInhomogeneousCochains X hX
local notation "G" => Multiplicative (ι → ℤ_[p])

/-- Evaluate a continuous one-cocycle at the lattice generators. -/
def oneCycleEval : (K).cycles 1 →ₗ[R] (ι → X.V) where
  toFun z i := ((K).iCycles 1 z) (fun _ ↦ ofAdd (Pi.single i 1))
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl

include ht in
omit [Finite ι] [DecidableEq ι] in
private theorem oneCycle_add (z : (K).cycles 1) (u v : ι → ℤ_[p]) :
    (K).iCycles 1 z (fun _ ↦ ofAdd (u + v)) =
      (K).iCycles 1 z (fun _ ↦ ofAdd u) + (K).iCycles 1 z (fun _ ↦ ofAdd v) := by
  let g : Fin 2 → G := ![ofAdd u, ofAdd v]
  have h := DFunLike.congr_fun ((K).moduleCat_d_iCycles_apply 1 2 z) g
  rw [continuousInhomogeneousCochains_d_one_apply, ht] at h
  change (K).iCycles 1 z (fun _ ↦ ofAdd v) - (K).iCycles 1 z (fun _ ↦ ofAdd (u + v)) +
    (K).iCycles 1 z (fun _ ↦ ofAdd u) = 0 at h
  exact (sub_eq_zero.mp (by rw [add_comm, add_sub_right_comm]; exact h)).symm

include ht in
/-- Vanishing on all coordinate generators forces vanishing by continuity. -/
theorem oneCycleEval_injective [T2Space X.V] : Function.Injective (oneCycleEval hX) := by
  let := Fintype.ofFinite ι
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let F : (ι → ℤ_[p]) →+ X.V := AddMonoidHom.mk'
    (fun v ↦ (K).iCycles 1 z (fun _ ↦ ofAdd v)) (oneCycle_add hX ht z)
  have hc : Continuous F := ((K).iCycles 1 z).continuous.comp
    (continuous_pi fun _ ↦ continuous_ofAdd)
  have hi (i : ι) : (fun r : ℤ_[p] ↦ F (r • Pi.single i 1)) = fun _ ↦ 0 := by
    apply PadicInt.denseRange_intCast.equalizer
      (hc.comp (continuous_id.smul continuous_const)) continuous_const
    funext n
    change F ((n : ℤ_[p]) • Pi.single i 1) = 0
    rw [Int.cast_smul_eq_zsmul, map_zsmul, show F (Pi.single i 1) = 0 from congrFun hz i,
      smul_zero]
  apply (K).moduleCat_iCycles_injective
  rw [map_zero]
  apply ContinuousMap.ext
  intro g
  rw [show g = fun _ ↦ g 0 from funext fun i ↦ congrArg g (Subsingleton.elim i 0)]
  change F (g 0).toAdd = 0
  have he (v : ι → ℤ_[p]) : v = ∑ i, v i • Pi.single i 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he (g 0).toAdd, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ congrFun (hi i) _

variable [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hR : t = (Ideal.span {(p : R)}).adicTopology)

include hR ht in
/-- A tuple of coefficients is represented by the sum of the corresponding
coordinate characters, with no chosen p-adic module structure. -/
theorem oneCycleEval_surjective : Function.Surjective (oneCycleEval hX) := by
  let := Fintype.ofFinite ι
  intro x
  let f : C(Fin 1 → G, X.V) := ⟨fun g ↦ ∑ i, PadicInt.toComplete p R ((g 0).toAdd i) • x i,
    continuous_finsetSum _ fun i _ ↦
      ((PadicInt.continuous_toComplete hR).comp
        ((continuous_apply i).comp (continuous_toAdd.comp (continuous_apply 0)))).smul
          continuous_const⟩
  have hf : (K).d 1 2 f = 0 := by
    ext g
    rw [continuousInhomogeneousCochains_d_one_apply, ht]
    simp only [f, ContinuousMap.coe_mk, toAdd_mul, Pi.add_apply, map_add, add_smul,
      Finset.sum_add_distrib, _root_.zero_apply]
    abel
  refine ⟨(K).moduleCatCyclesMk f 2 (CochainComplex.next ℕ 1) hf, ?_⟩
  funext i
  change (K).iCycles 1 _ (fun _ ↦ ofAdd (Pi.single i 1)) = x i
  rw [iCycles_moduleCatCyclesMk]
  simp [f, Pi.single_apply]

/-- Evaluate the first cohomology of décalage on the lattice generators. -/
def continuousDecalageOneEquiv [T2Space X.V] (ht : ∀ g x, X.ρ g x = x)
    (hR : t = (Ideal.span {(p : R)}).adicTopology) {a : R} (ha : IsSMulRegular X.V a) :
    (continuousDecalage hX ha).homology 1 ≃ₗ[R] (ι → X.V) :=
  (continuousDecalageOneIso hX ha ht).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective (oneCycleEval hX)
      ⟨oneCycleEval_injective hX ht, oneCycleEval_surjective hX ht hR⟩)

theorem continuousDecalageOneEquiv_apply [T2Space X.V] {a : R} (ha : IsSMulRegular X.V a)
    (x : (continuousDecalage hX ha).homology 1) (i : ι) :
    continuousDecalageOneEquiv hX ht hR ha x i =
      (K).iCycles 1 ((continuousDecalageOneIso hX ha ht).inv x)
        (fun _ ↦ ofAdd (Pi.single i 1)) := (rfl)

end TopRep
