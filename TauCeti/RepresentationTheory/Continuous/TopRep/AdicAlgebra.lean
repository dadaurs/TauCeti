/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicSum

/-!
# Adic representations from algebra actions

An action by algebra maps is linear and continuous in the module variable for
the adic topology. Joint continuity can be transported along a continuous
equivariant isomorphism, for example a completed coefficient expansion.
-/

public noncomputable section

namespace TopRep

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R] [t : TopologicalSpace R] {G : Type*} [Group G]
  {A : Type v} [Ring A] [Algebra R A] (I : Ideal R)

/-- Regard an action by algebra endomorphisms as a representation on the adic module. -/
@[expose] def adicAlgebraAction (hR : t = I.adicTopology) (f : G →* (A →ₐ[R] A)) :
    TopRep.{v} R G := by
  letI := I.adicModuleTopology A
  haveI : IsTopologicalAddGroup A := by infer_instance
  haveI : ContinuousSMul R A := adic_smul I hR A
  exact TopRep.of (X := A) ⟨{
    toFun := fun g ↦ ⟨(f g).toLinearMap, LinearMap.continuous_adicModuleTopology _ I⟩
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h ↦ by rw [map_mul]; rfl }⟩

variable {X Y : TopRep.{v} R G}

/-- Build an isomorphism of representations from a bicontinuous linear equivalence. -/
def isoOfContinuousEquiv (e : X.V ≃ₗ[R] Y.V) (he : Continuous e)
    (hi : Continuous e.symm) (h : ∀ g x, e (X.ρ g x) = Y.ρ g (e x)) : X ≅ Y where
  hom := ConcreteCategory.ofHom (C := TopRep R G) {
    toLinearMap := e.toLinearMap
    cont := he
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext (h g) }
  inv := ConcreteCategory.ofHom (C := TopRep R G) {
    toLinearMap := e.symm.toLinearMap
    cont := hi
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun y ↦ by
      change e.symm (Y.ρ g y) = X.ρ g (e.symm y)
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply] }
  hom_inv_id := by
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    ext x
    exact e.apply_symm_apply x

theorem isoOfContinuousEquiv_hom_apply (e : X.V ≃ₗ[R] Y.V) (he : Continuous e)
    (hi : Continuous e.symm) (h : ∀ g x, e (X.ρ g x) = Y.ρ g (e x)) (x : X.V) :
    (isoOfContinuousEquiv (X := X) (Y := Y) e he hi h).hom.hom x = e x := (rfl)

theorem isoOfContinuousEquiv_inv_apply (e : X.V ≃ₗ[R] Y.V) (he : Continuous e)
    (hi : Continuous e.symm) (h : ∀ g x, e (X.ρ g x) = Y.ρ g (e x)) (y : Y.V) :
    (isoOfContinuousEquiv (X := X) (Y := Y) e he hi h).inv.hom y = e.symm y := (rfl)

/-- A scalar regular on one realization is regular on every isomorphic realization. -/
theorem regular_of_iso (e : X ≅ Y) {a : R} (ha : IsSMulRegular Y.V a) :
    IsSMulRegular X.V a := by
  intro x y h
  have h' : e.hom.hom x = e.hom.hom y :=
    ha (by simpa only [map_smul] using congrArg e.hom.hom h)
  have hh := congrArg e.inv.hom h'
  change (e.hom ≫ e.inv).hom x = (e.hom ≫ e.inv).hom y at hh
  rw [e.hom_inv_id] at hh
  exact hh

/-- Joint continuity is invariant under isomorphisms of topological representations. -/
theorem continuous_action_of_iso [TopologicalSpace G] (e : X ≅ Y)
    (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2) :
    Continuous fun q : G × X.V ↦ X.ρ q.1 q.2 := by
  have h := e.inv.hom.continuous.comp
    (hY.comp (continuous_fst.prodMk (e.hom.hom.continuous.comp continuous_snd)))
  refine h.congr ?_
  intro q
  change e.inv.hom (Y.ρ q.1 (e.hom.hom q.2)) = _
  rw [← e.hom.hom.isIntertwining]
  change (e.hom ≫ e.inv).hom _ = _
  rw [e.hom_inv_id]
  rfl

end TopRep
