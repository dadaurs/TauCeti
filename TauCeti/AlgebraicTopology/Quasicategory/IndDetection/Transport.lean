/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ConeSpaces
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace

/-!
# Mapping spaces and transport along the adjunction unit

For a functor with a right adjoint, the action on maps from a fixed object
identifies under adjunction with postcomposition by the unit at the target.
We compare the cone-space formulation of postcomposition with the simplicial
map on right mapping spaces, keeping the source and target independent.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

namespace slice

/-- Pushing forward cones on a point induces an isomorphism in the homotopy
category of spaces precisely when the map of right mapping spaces is a weak
homotopy equivalence. -/
theorem isIso_pushforwardClass_iff (F : C ⟶ D) (x y : C _⦋0⦌)
    {q : Δ[0] ⟶ D} (h : yonedaEquiv.symm y ≫ F = q) :
    IsIso (pushforwardClass F h x) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y F) := by
  have hq : q = yonedaEquiv.symm (F.app _ y) := by rw [← h, yonedaEquiv_symm_comp]
  obtain rfl := hq
  have he : (rightMappingSpace.sliceFiberIso x y).inv ≫ pushforward F h x =
      rightMappingSpace.map x y F ≫ (rightMappingSpace.sliceFiberIso _ _).inv := by
    rw [← cancel_mono (fiber (π (yonedaEquiv.symm (F.app _ y))) (F.app _ x)).ι,
      Category.assoc, Category.assoc, pushforward_ι]
    exact rightMappingSpace.sliceFiberIso_inv_comp_map x y F
  rw [pushforwardClass_def, SpacesΔ.isIso_homotopyClass_iff]
  constructor
  · intro _
    have := IsWeakHomotopyEquivalence.comp (rightMappingSpace.sliceFiberIso x y).inv
      (pushforward F h x)
    rw [he] at this
    exact IsWeakHomotopyEquivalence.of_postcomp _ (rightMappingSpace.sliceFiberIso _ _).inv
  · intro _
    have := IsWeakHomotopyEquivalence.comp (rightMappingSpace.map x y F)
      (rightMappingSpace.sliceFiberIso _ _).inv
    rw [← he] at this
    exact IsWeakHomotopyEquivalence.of_precomp (rightMappingSpace.sliceFiberIso x y).inv _

private theorem isIso_restrictionClass_iff_of_comp {K L : SSet.{u}} {s : K ⟶ C}
    {p : L ⟶ C} (i : L ⟶ K) (h : i ≫ s = p) (x : C _⦋0⦌) :
    IsIso (restrictionClass i h x) ↔ IsIso (restrictionClass (p := s) i rfl x) := by
  subst p
  rfl

end slice

open slice

/-- On diagrams indexed by a point, transport along an edge is invertible
precisely when restriction of cones to the target of that edge is invertible. -/
theorem Homotopy.isIso_diagramTransportClass_iff_restrictionClass {p q : Δ[0] ⟶ C}
    (H : Homotopy p q) (x : C _⦋0⦌) {s : Δ[1] ⟶ C} (hs : snd Δ[0] Δ[1] ≫ s = H.h) :
    IsIso (H.diagramTransportClass x) ↔
      IsIso (restrictionClass (p := s) (stdSimplex.δ (0 : Fin 2)) rfl x) := by
  have h₀ : leftAnodyneExtensions (ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1]) := by
    rw [ι₀_snd, ← stdSimplex.δ_one_eq_const, CosimplicialObject.δ,
      SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_zero 0
  have hs₀ : (ι₀ ≫ snd Δ[0] Δ[1]) ≫ s = p := by rw [Category.assoc, hs, H.h₀]
  have := isIso_restrictionClass_of_leftAnodyneExtensions _ h₀ hs₀ x
  rw [← isIso_comp_left_iff (restrictionClass _ hs₀ x),
    H.restrictionClass_comp_diagramTransportClass x _ hs,
    isIso_restrictionClass_iff_of_comp, ι₁_snd, stdSimplex.δ_zero_eq_const]

end SSet

namespace CategoryTheory.Bicategory.Adjunction

open SSet SSet.slice SSet.Homotopy

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)

include hH

/-- Pushing cones forward along a left adjoint is invertible at a fixed
apex if and only if transport along the unit on the diagram is invertible. -/
theorem isIso_diagramTransportClass_unit_iff {K : SSet.{u}} {p : K ⟶ C.obj}
    (J : Homotopy p ((p ≫ F.hom) ≫ G.hom)) (hJ : J.h = p ▷ Δ[1] ≫ H.h) (x : C.obj _⦋0⦌) :
    IsIso (J.diagramTransportClass x) ↔ IsIso (pushforwardClass (p := p) F.hom rfl x) := by
  have he : pushforwardClass (p := p) F.hom rfl x ≫
      coneComparison G.hom (p ≫ F.hom) (F.hom.app _ x) (H.component x) =
      J.diagramTransportClass x := by
    have h := H.pushforwardClass_comp_diagramTransportClass x J hJ (Category.comp_id p)
      (Category.assoc p F.hom G.hom).symm
    rw [pushforwardClass_id] at h
    rw [coneComparison_def, pushforwardClass_comp_assoc]
    exact h.symm.trans (Category.id_comp _)
  have := adj.isIso_coneComparison_of_homotopyClass₂_eq_unit H hH (p ≫ F.hom) x
  rw [← he, isIso_comp_right_iff]

/-- The map of mapping spaces from a fixed source is a weak homotopy
equivalence precisely when postcomposition by the unit at the target acts
invertibly on the space of maps out of that source. -/
theorem isIso_restrictionClass_unit_iff (x y : C.obj _⦋0⦌) :
    IsIso (restrictionClass (p := SSet.yonedaEquiv.symm (H.component y).edge)
      (stdSimplex.δ (0 : Fin 2)) rfl x) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.hom) := by
  let p := SSet.yonedaEquiv.symm y
  let J : Homotopy p ((p ≫ F.hom) ≫ G.hom) := Homotopy.mk' (p ▷ Δ[1] ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀, Category.comp_id])
    (by rw [ι₁_comp_assoc, H.h₁, Category.assoc])
  have hs : snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (H.component y).edge = J.h := by
    have hp : p = SSet.const y := (SSet.yonedaEquiv.symm_apply_eq).2 (yonedaEquiv_const y).symm
    rw [component_edge, Equiv.symm_apply_apply, mk'_h, hp, const_whiskerRight, Category.assoc]
  rw [← J.isIso_diagramTransportClass_iff_restrictionClass x hs,
    adj.isIso_diagramTransportClass_unit_iff H hH J (mk'_h ..),
    isIso_pushforwardClass_iff F.hom x y]

end CategoryTheory.Bicategory.Adjunction
