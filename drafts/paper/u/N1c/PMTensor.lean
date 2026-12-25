/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import TauCeti.RingTheory.Perfect.PointModule.Basic

/-!
# Tensor products of modules on functors of perfect rings, on elements

The value of a tensor product `M ⊗ N` of modules on a functor `F` of perfect rings at a point
`x ∈ F(A)` is `M_x ⊗[A] N_x`. This file describes tensor products of morphisms and the associator on
pure tensors, and shows that a morphism out of `M ⊗ N` is determined by its values on them.

## Main declarations

* `TauCeti.PointModule.tensor_hom_ext`: morphisms out of `M ⊗ N` which agree on pure tensors are
  equal.
* `TauCeti.PointModule.appAt_whiskerLeft_tmul`, `TauCeti.PointModule.appAt_whiskerRight_tmul`,
  `TauCeti.PointModule.appAt_associator_hom_tmul`: the values of `M ◁ φ`, `φ ▷ N` and the associator
  on pure tensors.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M N P Q : PointModule F} {A : PerfAlg.{u} p}

/-- The component of a composite of morphisms is the composite of their components. -/
theorem appAt_comp (φ : M ⟶ N) (ψ : N ⟶ P) (x : F.obj A) (a : M.value x) :
    appAt (φ ≫ ψ) x a = appAt ψ x (appAt φ x a) :=
  (rfl)

/-- Morphisms out of a tensor product of modules on a functor of perfect rings are equal if they
agree on pure tensors. -/
theorem tensor_hom_ext {φ ψ : M ⊗ N ⟶ P}
    (h : ∀ (A : PerfAlg.{u} p) (x : F.obj A) (a : M.value x) (b : N.value x),
      appAt φ x (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] N.value x) =
        appAt ψ x (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] N.value x)) : φ = ψ :=
  PresheafOfModules.hom_ext fun X ↦ ModuleCat.MonoidalCategory.tensor_ext
    (h X.unop.unop.obj X.unop.unop.val)

/-- Morphisms out of a tensor product `(M ⊗ N) ⊗ P` of modules on a functor of perfect rings are
equal if they agree on pure tensors. -/
theorem tensor_hom_ext₃ {φ ψ : (M ⊗ N) ⊗ P ⟶ Q}
    (h : ∀ (A : PerfAlg.{u} p) (x : F.obj A) (a : M.value x) (b : N.value x) (c : P.value x),
      appAt φ x (a ⊗ₜ[A.obj] b ⊗ₜ[A.obj] c : (M.value x ⊗[A.obj] N.value x) ⊗[A.obj] P.value x) =
        appAt ψ x (a ⊗ₜ[A.obj] b ⊗ₜ[A.obj] c :
          (M.value x ⊗[A.obj] N.value x) ⊗[A.obj] P.value x)) : φ = ψ :=
  PresheafOfModules.hom_ext fun X ↦ ModuleCat.MonoidalCategory.tensor_ext₃'
    (h X.unop.unop.obj X.unop.unop.val)

/-- The value of `M ◁ φ` on a pure tensor. -/
@[simp]
theorem appAt_whiskerLeft_tmul (M : PointModule F) (φ : N ⟶ P) (x : F.obj A) (a : M.value x)
    (b : N.value x) :
    appAt (M ◁ φ) x (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] N.value x) =
      (a ⊗ₜ[A.obj] appAt φ x b : M.value x ⊗[A.obj] P.value x) :=
  (rfl)

/-- The value of `φ ▷ N` on a pure tensor. -/
@[simp]
theorem appAt_whiskerRight_tmul (φ : M ⟶ P) (N : PointModule F) (x : F.obj A) (a : M.value x)
    (b : N.value x) :
    appAt (φ ▷ N) x (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] N.value x) =
      (appAt φ x a ⊗ₜ[A.obj] b : P.value x ⊗[A.obj] N.value x) :=
  (rfl)

/-- The value of `φ ⊗ₘ ψ` on a pure tensor. -/
@[simp]
theorem appAt_tensorHom_tmul (φ : M ⟶ P) (ψ : N ⟶ Q) (x : F.obj A) (a : M.value x)
    (b : N.value x) :
    appAt (φ ⊗ₘ ψ) x (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] N.value x) =
      (appAt φ x a ⊗ₜ[A.obj] appAt ψ x b : P.value x ⊗[A.obj] Q.value x) :=
  (rfl)

/-- The value of the associator on a pure tensor. -/
@[simp]
theorem appAt_associator_hom_tmul (M N P : PointModule F) (x : F.obj A) (a : M.value x)
    (b : N.value x) (c : P.value x) :
    appAt (α_ M N P).hom x
        (a ⊗ₜ[A.obj] b ⊗ₜ[A.obj] c : (M.value x ⊗[A.obj] N.value x) ⊗[A.obj] P.value x) =
      (a ⊗ₜ[A.obj] (b ⊗ₜ[A.obj] c) : M.value x ⊗[A.obj] (N.value x ⊗[A.obj] P.value x)) :=
  (rfl)

end TauCeti.PointModule
