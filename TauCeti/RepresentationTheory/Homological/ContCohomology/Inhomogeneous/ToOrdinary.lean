/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Restriction from continuous cochains to ordinary group cochains

The source has jointly continuous action. The comparison uses an arbitrary
abstract group homomorphism and a compatible linear map on coefficients.
No topology on the ordinary group or its representation is needed.
-/

public noncomputable section

namespace TopRep

open CategoryTheory

universe u

variable {k G D : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group D]
  (X : TopRep.{u} k G) (A : Rep k D) (φ : D →* G) (e : X.V →ₗ[k] A)
  (he : ∀ g m, e (X.ρ (φ g) m) = A.ρ g (e m))
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)

/-- Restrict continuous cochains along an abstract group homomorphism. -/
def toOrdinaryCochains :
    continuousInhomogeneousCochains X hX ⟶ groupCohomology.inhomogeneousCochains A :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom
    { toFun := fun c : C(Fin n → G, X.V) ↦ fun q : Fin n → D ↦ e (c (φ ∘ q))
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add e _ _
      map_smul' := fun r _ ↦ funext fun _ ↦ map_smul e r _ })
    fun n ↦ by
      ext c g
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        CochainComplex.of_d, continuousInhomogeneousCochainsD_apply,
        inhomogeneousCochains.d_hom_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add, map_sum]
      congr 1
      · exact he (g 0) _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Fin.comp_contractNth (· * ·) (· * ·) (map_mul φ)]

@[simp]
theorem toOrdinaryCochains_apply (n : ℕ) (c : C(Fin n → G, X.V)) (g : Fin n → D) :
    ((toOrdinaryCochains X A φ e he hX).f n).hom c g = e (c (φ ∘ g)) := (rfl)

theorem toOrdinaryCochains_injective [T2Space X.V] (hφ : DenseRange φ)
    (hi : Function.Injective e) (n : ℕ) :
    Function.Injective ((toOrdinaryCochains X A φ e he hX).f n).hom := by
  intro a b h
  apply ContinuousMap.coe_injective (X := Fin n → G) (Y := X.V)
  have hd : DenseRange (fun q : Fin n → D ↦ φ ∘ q) :=
    DenseRange.piMap (f := fun _ ↦ φ) fun _ ↦ hφ
  apply hd.equalizer a.continuous b.continuous
  exact funext fun q ↦ hi (congrFun h q)

end TopRep
