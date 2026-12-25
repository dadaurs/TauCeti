/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Elements
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Category.Ring.PerfAlg

import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Modules on functors of perfect rings
-/

public section

open CategoryTheory Opposite TensorProduct

universe u

namespace TauCeti

variable {p : ℕ}

/-- The coefficient ring `(A, x) ↦ A` on the category of points of `F`. -/
abbrev pointRing (F : PerfAlg.{u} p ⥤ Type u) : (F.Elementsᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ Functor.Elements.π F ⋙ ObjectProperty.ι _

/-- Modules on a functor `F` of perfect rings: an `A`-module for each point `x ∈ F(A)`, and
compatible semilinear transition maps along the maps of perfect rings. -/
abbrev PointModule (F : PerfAlg.{u} p ⥤ Type u) :=
  PresheafOfModules.{u} (pointRing F ⋙ forget₂ CommRingCat RingCat)

namespace PointModule

variable {F G H : PerfAlg.{u} p ⥤ Type u} {A B C : PerfAlg.{u} p}

/-! ### Values and transition maps -/

section Restrict

variable (M : PointModule F)

/-- The value of a module on `F` at a point `x ∈ F(A)`, an `A`-module. -/
abbrev value (x : F.obj A) : ModuleCat.{u} A.obj :=
  M.obj (op (op (F.elementsMk A x)))

/-- The transition map `M_x ⟶ M_y` along `f : A ⟶ B` with `F(f) x = y`. It is semilinear over
`f`. -/
noncomputable def restrict (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y) :
    M.value x ⟶ (ModuleCat.restrictScalars f.hom.hom).obj (M.value y) :=
  M.map (X := op (op (F.elementsMk A x))) (Y := op (op (F.elementsMk B y)))
    (Functor.Elements.homMk (x := F.elementsMk A x) (y := F.elementsMk B y) f h).op.op

/-- The transition maps of a module on `F` are the structure maps of the underlying presheaf of
modules on the category of points. -/
theorem map_eq_restrict {X Y : (F.Elementsᵒᵖ)ᵒᵖ} (g : X ⟶ Y) :
    M.map g = M.restrict g.unop.unop.hom g.unop.unop.map_val :=
  (rfl)

/-- The transition maps are semilinear. -/
theorem restrict_smul (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y) (r : A.obj)
    (a : M.value x) :
    M.restrict f h (r • a) =
      (HSMul.hSMul (α := B.obj) (β := M.value y) (f.hom.hom r) (M.restrict f h a) : M.value y) :=
  (M.restrict f h).hom.map_smul r a

/-- The transition map along the identity is the identity. -/
@[simp]
theorem restrict_id (x : F.obj A) (h : F.map (𝟙 A) x = x) (a : M.value x) :
    (M.restrict (𝟙 A) h a : M.value x) = a := by
  exact M.map_id_apply _ a


theorem restrict_r1 (f : A ⟶ B) (g : B ⟶ C) {x : F.obj A} {y : F.obj B} {z : F.obj C}
    (h : F.map f x = y) (h' : F.map g y = z) (h'' : F.map (f ≫ g) x = z) (a : M.value x) :
    M.restrict g h' (M.restrict f h a) = M.restrict (f ≫ g) h'' a := sorry
theorem restrict_r2 (f : A ⟶ B) (g : B ⟶ C) {x : F.obj A} {y : F.obj B} {z : F.obj C}
    (h : F.map f x = y) (h' : F.map g y = z) (h'' : F.map (f ≫ g) x = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict (f ≫ g) h'' a := by
  have := (M.map_comp_apply
    (Functor.Elements.homMk (x := F.elementsMk A x) (y := F.elementsMk B y) f h).op.op
    (Functor.Elements.homMk (x := F.elementsMk B y) (y := F.elementsMk C z) g h').op.op a).symm
  exact this
theorem restrict_r3 (f : A ⟶ B) (g : B ⟶ C) {x : F.obj A} {y : F.obj B} {z : F.obj C}
    (h : F.map f x = y) (h' : F.map g y = z) (h'' : F.map (f ≫ g) x = z) (a : M.value x) :
    M.restrict (f ≫ g) h'' a = M.restrict g h' (M.restrict f h a) := sorry
end Restrict
end PointModule
end TauCeti
