/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic

/-!
# Reading low-degree ordinary cochains in a coefficient module

Transport the differentials of Mathlib's inhomogeneous complex through
an additive identification of its coefficients with a group module.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open CategoryTheory groupCohomology

universe u

variable {k D : Type u} [CommRing k] [Group D] {A : Rep k D}
  {M : Type*} [AddCommGroup M] (e : M ≃+ A)

/-- Read a degree-one cochain as a function of one group element. -/
def readCochain1 : (inhomogeneousCochains A).X 1 →+ (D → M) where
  toFun c g := e.symm ((cochainsIso₁ A).hom c g)
  map_zero' := by ext; simp; rfl
  map_add' := by intros; ext; simp

/-- Read a degree-two cochain as a function on pairs. -/
def readCochain2 : (inhomogeneousCochains A).X 2 →+ (D × D → M) where
  toFun c g := e.symm ((cochainsIso₂ A).hom c g)
  map_zero' := by ext; simp; rfl
  map_add' := by intros; ext; simp

theorem readCochain1_apply (c : (inhomogeneousCochains A).X 1) (g : D) :
    readCochain1 e c g = e.symm (c fun _ ↦ g) := (rfl)

theorem readCochain2_apply (c : (inhomogeneousCochains A).X 2) (g : D × D) :
    readCochain2 e c g = e.symm (c ![g.1, g.2]) := (rfl)

theorem readCochain1_injective : Function.Injective (readCochain1 e) := by
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso (cochainsIso₁ A).hom).1
  exact funext fun g ↦ e.symm.injective (congrFun h g)

theorem readCochain2_injective : Function.Injective (readCochain2 e) := by
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso (cochainsIso₂ A).hom).1
  exact funext fun g ↦ e.symm.injective (congrFun h g)

theorem readCochain1_surjective : Function.Surjective (readCochain1 e) := by
  intro c
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (cochainsIso₁ A).hom).2 (e ∘ c)
  refine ⟨x, funext fun g ↦ ?_⟩
  change e.symm ((cochainsIso₁ A).hom x g) = _
  rw [hx, Function.comp_apply, e.symm_apply_apply]

variable [DistribMulAction D M] (he : ∀ g m, e (g • m) = A.ρ g (e m))

include he in
theorem readCochain1_d (c : (inhomogeneousCochains A).X 0) (g : D) :
    readCochain1 e ((inhomogeneousCochains A).d 0 1 c) g =
      g • e.symm (c Fin.elim0) - e.symm (c Fin.elim0) := by
  have h := ConcreteCategory.congr_hom (comp_d₀₁_eq A) c
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  change e.symm ((cochainsIso₁ A).hom _ g) = _
  rw [← h]
  apply e.injective
  rw [e.apply_symm_apply, map_sub, he, e.apply_symm_apply]
  rfl

include he in
theorem readCochain2_d (c : (inhomogeneousCochains A).X 1) (g h : D) :
    readCochain2 e ((inhomogeneousCochains A).d 1 2 c) (g, h) =
      g • readCochain1 e c h - readCochain1 e c (g * h) + readCochain1 e c g := by
  have eq := ConcreteCategory.congr_hom (comp_d₁₂_eq A) c
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at eq
  change e.symm ((cochainsIso₂ A).hom _ (g, h)) = _
  rw [← eq]
  apply e.injective
  have hread (x : D) : e (readCochain1 e c x) = (cochainsIso₁ A).hom c x :=
    e.apply_symm_apply _
  simp only [e.apply_symm_apply, map_add, map_sub, he, hread]
  rfl

include he in
theorem readCochain2_isCocycle (c : (inhomogeneousCochains A).X 2)
    (hc : (inhomogeneousCochains A).d 2 3 c = 0) :
    groupCohomology.IsCocycle₂ (readCochain2 e c) := by
  have h := ConcreteCategory.congr_hom (comp_d₂₃_eq A) c
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hc, map_zero] at h
  apply (mem_cocycles₂_iff_of_equiv (MulEquiv.refl D) e he _).mp
  have hr : (fun g : D × D ↦ e (readCochain2 e c (g.1, g.2))) = (cochainsIso₂ A).hom c :=
    funext fun g ↦ e.apply_symm_apply _
  change (fun g : D × D ↦ e (readCochain2 e c (g.1, g.2))) ∈ cocycles₂ A
  rw [hr]
  exact h

end TauCeti.ContCohomology
