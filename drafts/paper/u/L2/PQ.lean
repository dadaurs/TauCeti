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
projection `N.mkQ : M ⟶ N.quotient`. It is surjective on values, with kernel `N`.

## Main definitions

* `PresheafOfModules.Submodule.quotient`: the quotient of `M` by `N`.
* `PresheafOfModules.Submodule.mkQ`: the projection `M ⟶ N.quotient`.

## Main results

* `PresheafOfModules.Submodule.mkQ_app_surjective`,
  `PresheafOfModules.Submodule.mkQ_app_eq_zero_iff`: the projection is surjective on values, with
  kernel `N`.
-/

public section

open CategoryTheory

universe v v₁ u₁ u

namespace PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}} {M : PresheafOfModules.{v} R}
  (N : M.Submodule)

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

end PresheafOfModules.Submodule
