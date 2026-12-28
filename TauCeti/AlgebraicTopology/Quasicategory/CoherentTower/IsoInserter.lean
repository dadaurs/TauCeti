/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# The simplicial iso-inserter

The iso-inserter of parallel maps `f g : X ⟶ Y` parametrizes a point of `X` together with
a coherent isomorphism in `Y` between its two images. The same description holds with
arbitrary simplicial parameters. The forgetful map is an inner fibration when `Y` is a
quasicategory. Applied to the identity and the shift on a product, this construction
encodes the comparisons in Scholze, *Geometry and Higher Category Theory*, Definition 6.1.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalClosed Simplicial

namespace SSet

namespace coherentIso

/-- The two endpoints of the walking isomorphism. -/
def ends : (∂Δ[1] : SSet.{u}) ⟶ coherentIso :=
  ∂Δ[1].ι ≫ edgeInclusion

instance : Mono ends.{u} := by unfold ends; infer_instance

@[simp, reassoc]
lemma ι_one_ends : boundary.ι 1 ≫ ends.{u} = yonedaEquiv.symm x₀ := by
  apply yonedaEquiv.injective
  rw [ends, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_edgeInclusion,
    hom.src_eq, Equiv.apply_symm_apply]

@[simp, reassoc]
lemma ι_zero_ends : boundary.ι 0 ≫ ends.{u} = yonedaEquiv.symm x₁ := by
  apply yonedaEquiv.injective
  rw [ends, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_edgeInclusion,
    hom.tgt_eq, Equiv.apply_symm_apply]

end coherentIso

variable {X Y K : SSet.{u}} (f g : X ⟶ Y)

/-- The two functors, combined into a family of maps on the boundary of an edge. -/
noncomputable def boundaryPair : X ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y :=
  (ihomSwapEquiv _ _ _).symm (boundary.descOne ((ihomObj₀Equiv X Y).symm f)
    ((ihomObj₀Equiv X Y).symm g))

open coherentIso

lemma comp_boundaryPair_eq_iff (x : K ⟶ X) (p : K ⟶ (ihom coherentIso).obj Y) :
    x ≫ boundaryPair f g = p ≫ (pre ends).app Y ↔
      x ≫ f = p ≫ evalAt x₀ Y ∧ x ≫ g = p ≫ evalAt x₁ Y := by
  rw [← (ihomSwapEquiv _ _ _).injective.eq_iff, ihomSwapEquiv_comp,
    ihomSwapEquiv_comp_pre_app, boundaryPair, Equiv.apply_symm_apply]
  have h {a b : (∂Δ[1] : SSet.{u}) ⟶ (ihom K).obj Y} :
      a = b ↔ boundary.ι 1 ≫ a = boundary.ι 1 ≫ b ∧ boundary.ι 0 ≫ a = boundary.ι 0 ≫ b :=
    ⟨fun e ↦ by rw [e]; exact ⟨rfl, rfl⟩,
      fun e ↦ boundary.isPushout_ι_one_ι_zero.hom_ext e.1 e.2⟩
  rw [h, reassoc_of% boundary.ι_one_comp_descOne,
    reassoc_of% boundary.ι_zero_comp_descOne,
    ι_one_ends_assoc, ι_zero_ends_assoc]
  simp only [yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm,
    Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq, ihomObj₀Equiv_ihomSwapEquiv_app]

/-- The iso-inserter, formed using the nerve of the walking isomorphism. -/
noncomputable def isoInserter : SSet.{u} :=
  pullback (boundaryPair f g) ((pre ends).app Y)

namespace isoInserter

/-- Forget the comparison. -/
noncomputable def forget : isoInserter f g ⟶ X := pullback.fst _ _

/-- The universal coherent comparison. -/
noncomputable def path : isoInserter f g ⟶ (ihom coherentIso).obj Y := pullback.snd _ _

instance [Quasicategory Y] : InnerFibration (forget f g) :=
  InnerFibration.of_isPullback (IsPullback.of_hasPullback (boundaryPair f g)
    ((pre ends).app Y)).flip

instance [Quasicategory X] [Quasicategory Y] : Quasicategory (isoInserter f g) :=
  quasicategory_of_innerFibration (forget f g)

@[reassoc (attr := simp)]
lemma path_source : path f g ≫ evalAt x₀ Y = forget f g ≫ f :=
  ((comp_boundaryPair_eq_iff f g (forget f g) (path f g)).mp pullback.condition).1.symm

@[reassoc (attr := simp)]
lemma path_target : path f g ≫ evalAt x₁ Y = forget f g ≫ g :=
  ((comp_boundaryPair_eq_iff f g (forget f g) (path f g)).mp pullback.condition).2.symm

variable {f g}

/-- A family with a coherent comparison induces a map to the iso-inserter. -/
noncomputable def lift (x : K ⟶ X) (p : K ⟶ (ihom coherentIso).obj Y)
    (h₀ : p ≫ evalAt x₀ Y = x ≫ f) (h₁ : p ≫ evalAt x₁ Y = x ≫ g) :
    K ⟶ isoInserter f g :=
  pullback.lift x p ((comp_boundaryPair_eq_iff f g x p).mpr ⟨h₀.symm, h₁.symm⟩)

@[reassoc (attr := simp)]
lemma lift_forget (x : K ⟶ X) (p : K ⟶ (ihom coherentIso).obj Y) (h₀ h₁) :
    lift x p h₀ h₁ ≫ forget f g = x := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma lift_path (x : K ⟶ X) (p : K ⟶ (ihom coherentIso).obj Y) (h₀ h₁) :
    lift x p h₀ h₁ ≫ path f g = p := pullback.lift_snd _ _ _

@[ext]
lemma hom_ext {a b : K ⟶ isoInserter f g} (hx : a ≫ forget f g = b ≫ forget f g)
    (hp : a ≫ path f g = b ≫ path f g) : a = b :=
  pullback.hom_ext hx hp

end isoInserter

end SSet
