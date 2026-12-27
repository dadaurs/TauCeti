/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.Topology.AlexandrovDiscrete

/-!
# Ordinary and continuous cochains for a discrete source

For a discrete group the equivariant linear identification of coefficients
induces an isomorphism of inhomogeneous complexes and hence an isomorphism
from ordinary cohomology to the underlying module of continuous cohomology.
No finiteness of the group or discreteness of the coefficients is required.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex

variable {k G : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  (X : TopRep.{0} k G) (A : Rep k G) (e : A.V ≃ₗ[k] X.V)
  (he : ∀ g m, e (A.ρ g m) = X.ρ g (e m))
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)

/-- Every ordinary cochain on a discrete group is continuous. -/
def discreteSourceEquiv (n : ℕ) :
    (groupCohomology.inhomogeneousCochains A).X n ≃ₗ[k] C(Fin n → G, X.V) where
  toFun c := ⟨fun g ↦ e (c g), continuous_of_discreteTopology⟩
  invFun c g := e.symm (c g)
  left_inv c := funext fun g ↦ e.symm_apply_apply (c g)
  right_inv c := ContinuousMap.ext fun g ↦ e.apply_symm_apply (c g)
  map_add' c b := ContinuousMap.ext fun g ↦ map_add e (c g) (b g)
  map_smul' r c := ContinuousMap.ext fun g ↦ map_smul e r (c g)

/-- The inhomogeneous comparison is an isomorphism on the nose for a discrete group. -/
def discreteSourceIso :
    groupCohomology.inhomogeneousCochains A ≅ continuousInhomogeneousCochains X hX :=
  Hom.isoOfComponents (fun n ↦ (discreteSourceEquiv X A e n).toModuleIso) <| by
    rintro n _ rfl
    ext c g
    change ((continuousInhomogeneousCochains X hX).d n (n + 1)).hom
      (discreteSourceEquiv X A e n c) g =
        e (((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom c g)
    rw [continuousInhomogeneousCochains_d_apply, groupCohomology.inhomogeneousCochains.d_def,
      inhomogeneousCochains.d_hom_apply, map_add, map_sum, he]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

theorem discreteSourceIso_hom_apply (n : ℕ) (c : (Fin n → G) → A.V) (g : Fin n → G) :
    ((discreteSourceIso X A e he hX).hom.f n).hom c g = e (c g) := (rfl)

theorem discreteSourceIso_inv_apply (n : ℕ) (c : C(Fin n → G, X.V)) (g : Fin n → G) :
    ((discreteSourceIso X A e he hX).inv.f n).hom c g = e.symm (c g) := (rfl)

/-- Ordinary cohomology computes continuous cohomology for a discrete source. -/
def discreteSourceCohomologyIso (n : ℕ) :
    groupCohomology A n ≅
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) :=
  (homologyFunctor _ _ n).mapIso (discreteSourceIso X A e he hX) ≪≫
    continuousInhomogeneousCochainsHomologyIso X hX n

theorem discreteSourceCohomologyIso_inv (n : ℕ) :
    (discreteSourceCohomologyIso X A e he hX n).inv =
      (continuousInhomogeneousCochainsHomologyIso X hX n).inv ≫
        homologyMap (discreteSourceIso X A e he hX).inv n := by
  rfl

end TopRep
