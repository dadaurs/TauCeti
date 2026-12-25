/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

/-!
# Constructing morphisms of modules on functors of perfect rings

A morphism between modules on a functor `F` of perfect rings consists of a linear map between the
values at each point, compatible with the transition maps. `TauCeti.PointModule.homMk` and
`TauCeti.PointModule.isoMk` construct morphisms and isomorphisms from such data, in terms of
`TauCeti.PointModule.restrict`, and `TauCeti.PointModule.hom_ext` says that a morphism is determined
by its components.

## Main declarations

* `TauCeti.PointModule.hom_ext`: morphisms with the same components agree.
* `TauCeti.PointModule.homMk`, `TauCeti.PointModule.isoMk`: morphisms and isomorphisms from
  compatible linear maps and linear equivalences.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M N : PointModule F} {A : PerfAlg.{u} p}

/-- A morphism of modules on a functor of perfect rings is determined by its components. -/
theorem hom_ext {φ ψ : M ⟶ N}
    (h : ∀ (A : PerfAlg.{u} p) (x : F.obj A) (a : M.value x), appAt φ x a = appAt ψ x a) :
    φ = ψ := by
  ext X a
  exact h X.unop.unop.obj X.unop.unop.val a

/-- The morphism with given components, linear maps compatible with the transition maps. -/
noncomputable def homMk (l : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x →ₗ[A.obj] N.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y)
      (a : M.value x), l B y (M.restrict f h a) = N.restrict f h (l A x a)) : M ⟶ N where
  app X := ModuleCat.ofHom (l X.unop.unop.obj X.unop.unop.val)
  naturality {X Y} f := by
    ext a
    have e := h _ _ f.unop.unop.hom _ _ f.unop.unop.map_val a
    rw [restrict_eq_map, restrict_eq_map] at e
    exact e

/-- The components of the morphism with given components. -/
@[simp]
theorem appAt_homMk (l : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x →ₗ[A.obj] N.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y)
      (a : M.value x), l B y (M.restrict f h a) = N.restrict f h (l A x a)) (x : F.obj A)
    (a : M.value x) : appAt (homMk l h) x a = l A x a :=
  (rfl)

/-- The isomorphism with given components, linear equivalences compatible with the transition
maps. -/
noncomputable def isoMk (e : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x ≃ₗ[A.obj] N.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y)
      (a : M.value x), e B y (M.restrict f h a) = N.restrict f h (e A x a)) : M ≅ N :=
  PresheafOfModules.isoMk (fun X ↦ (e X.unop.unop.obj X.unop.unop.val).toModuleIso)
    fun _ _ f ↦ ((homMk (fun A x ↦ (e A x).toLinearMap) h).naturality f)

/-- The components of the isomorphism with given components. -/
@[simp]
theorem appAt_isoMk_hom (e : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x ≃ₗ[A.obj] N.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y)
      (a : M.value x), e B y (M.restrict f h a) = N.restrict f h (e A x a)) (x : F.obj A)
    (a : M.value x) : appAt (isoMk e h).hom x a = e A x a :=
  (rfl)

/-- The components of the inverse of the isomorphism with given components. -/
@[simp]
theorem appAt_isoMk_inv (e : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value x ≃ₗ[A.obj] N.value x)
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y)
      (a : M.value x), e B y (M.restrict f h a) = N.restrict f h (e A x a)) (x : F.obj A)
    (a : N.value x) : appAt (isoMk e h).inv x a = (e A x).symm a :=
  (rfl)

end TauCeti.PointModule
