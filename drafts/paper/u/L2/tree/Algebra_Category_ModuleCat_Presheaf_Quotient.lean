/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule

/-!
# Quotients of presheaves of modules

For a submodule `N` of a presheaf of modules `M` (Mathlib's `PresheafOfModules.Submodule`), this
file defines the quotient presheaf of modules `N.quotient`, with values `M(X) ⧸ N(X)`, and the
projection `N.mkQ : M ⟶ N.quotient`. It is surjective on values, with kernel `N`. It has the
universal property of a cokernel of the inclusion `N.ι`: a morphism that vanishes on `N` factors
through `N.mkQ`, uniquely because `N.mkQ` is an epimorphism. This is dual to the universal property
of `N.ι` in `TauCeti.Algebra.Category.ModuleCat.Presheaf.Submodule`.

## Main definitions

* `PresheafOfModules.Submodule.quotient`: the quotient of `M` by `N`.
* `PresheafOfModules.Submodule.mkQ`: the projection `M ⟶ N.quotient`.
* `PresheafOfModules.Submodule.desc`: the morphism from `N.quotient` induced by a morphism from `M`
  that vanishes on `N`.

## Main results

* `PresheafOfModules.Submodule.mkQ_app_surjective`,
  `PresheafOfModules.Submodule.mkQ_app_eq_zero_iff`: the projection is surjective on values, with
  kernel `N`.
* `PresheafOfModules.Submodule.ι_mkQ`, `PresheafOfModules.Submodule.mkQ_desc`: the inclusion of `N`
  followed by the projection is zero, and `N.desc φ hφ` factors `φ` through the projection.
-/

public section

open CategoryTheory

universe v v₁ u₁ u

namespace PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  {M P : PresheafOfModules.{v} R} (N : M.Submodule)

/-- The quotient of a presheaf of modules `M` by a submodule `N`, with values `M(X) ⧸ N(X)`. -/
noncomputable def quotient : PresheafOfModules.{v} R where
  obj X := ModuleCat.of _ (M.obj X ⧸ N.obj X)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _
    (_root_.Submodule.mapQ (N.obj X) (N.obj Y) (M.restrictₛₗ f) (N.map f))
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ x
    exact congrArg _ (M.map_id_apply X x)
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ x
    exact congrArg _ (M.map_comp_apply f g x)

/-- The projection from a presheaf of modules `M` to its quotient by a submodule. -/
noncomputable def mkQ : M ⟶ N.quotient where
  app X := ModuleCat.ofHom (N.obj X).mkQ

/-- The projection `M ⟶ N.quotient` is surjective on values. -/
theorem mkQ_app_surjective (X : Cᵒᵖ) : Function.Surjective (N.mkQ.app X) :=
  (N.obj X).mkQ_surjective

/-- The kernel of the projection `M ⟶ N.quotient` is `N`. -/
@[simp]
theorem mkQ_app_eq_zero_iff {X : Cᵒᵖ} {x : M.obj X} : N.mkQ.app X x = 0 ↔ x ∈ N.obj X :=
  _root_.Submodule.Quotient.mk_eq_zero _

/-- The projection `M ⟶ N.quotient` is an epimorphism. -/
instance : Epi N.mkQ :=
  epi_of_surjective fun X ↦ N.mkQ_app_surjective X

/-- The inclusion of `N` followed by the projection `M ⟶ N.quotient` is zero. -/
@[reassoc (attr := simp)]
theorem ι_mkQ : N.ι ≫ N.mkQ = 0 := by
  ext X x
  exact N.mkQ_app_eq_zero_iff.mpr x.property

/-- A morphism from `M` that vanishes on `N` factors through the quotient of `M` by `N`. -/
noncomputable def desc (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) :
    N.quotient ⟶ P where
  app X := ModuleCat.ofHom ((N.obj X).liftQ (φ.app X).hom (hφ X))
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ x
    exact naturality_apply φ f x

/-- `N.desc φ hφ` factors `φ` through the projection `N.mkQ`. -/
@[reassoc (attr := simp)]
theorem mkQ_desc (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) :
    N.mkQ ≫ N.desc φ hφ = φ :=
  (rfl)

/-- On values, `N.desc φ hφ` carries the class of `x` to `φ x`. -/
@[simp]
theorem desc_app_mkQ_app (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) (X : Cᵒᵖ)
    (x : M.obj X) : (N.desc φ hφ).app X (N.mkQ.app X x) = φ.app X x :=
  (rfl)

end PresheafOfModules.Submodule
