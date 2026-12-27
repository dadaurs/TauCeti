/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.QuadraticPrimitive
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Tactic.Abel

/-!
# An explicit coboundary for a degree-one cup square

Write the cocycle condition on a one-cochain as the middle coface
being the sum of the front and back cofaces. A quadratic primitive
for multiplication then makes the front edge times the back edge
an alternating coboundary. For delta algebras at two, the required
primitive is the delta operation and no regularity of two is needed.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TauCeti.DeltaRing
open scoped Simplicial

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] (X : CosimplicialObject (CommAlgCat.{v} R))

/-- The degree-one differential on the underlying module cochains. -/
abbrev oneCoboundary (x : X.obj ⦋1⦌) : X.obj ⦋2⦌ :=
  let F : CommAlgCat.{v} R ⥤ ModuleCat.{v} R :=
    forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
  (((alternatingCofaceMapComplex _).obj (X ⋙ F)).d 1 2).hom x

theorem oneCoboundary_eq (x : X.obj ⦋1⦌) :
    oneCoboundary X x = (X.δ 0).hom x - (X.δ 1).hom x + (X.δ 2).hom x := by
  let F : CommAlgCat.{v} R ⥤ ModuleCat.{v} R :=
    forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
  let Y : CosimplicialObject (ModuleCat.{v} R) := X ⋙ F
  have h : ((alternatingCofaceMapComplex _).obj Y).d 1 2 = Y.δ 0 - Y.δ 1 + Y.δ 2 := by
    erw [alternatingCofaceMapComplex_obj_d, AlternatingCofaceMapComplex.objD,
      Fin.sum_univ_three]
    change (1 : ℤ) • Y.δ 0 + (-1 : ℤ) • Y.δ 1 + (1 : ℤ) • Y.δ 2 = _
    rw [one_zsmul, neg_one_zsmul, one_zsmul, sub_eq_add_neg]
  exact ConcreteCategory.congr_hom h x

variable {X} {x : X.obj ⦋1⦌} (hx : oneCoboundary X x = 0)

include hx in
theorem middle_coface_eq :
    (X.δ 1).hom x = (X.δ 2).hom x + (X.δ 0).hom x := by
  rw [oneCoboundary_eq, add_comm, ← add_sub_assoc] at hx
  exact (sub_eq_zero.mp hx).symm

include hx in
theorem cup_square_of_quadratic (q : X.obj ⦋1⦌ → X.obj ⦋1⦌) (Q : X.obj ⦋2⦌ → X.obj ⦋2⦌)
    (h : ∀ i : Fin 3, (X.δ i).hom (q x) = Q ((X.δ i).hom x))
    (hQ : ∀ a b, Q (a + b) = Q a + Q b - a * b) :
    oneCoboundary X (q x) = (X.δ 2).hom x * (X.δ 0).hom x := by
  rw [oneCoboundary_eq, h, h, h, middle_coface_eq hx, hQ]
  abel

include hx in
/-- The dyadic primitive works over any delta ring at two, including rings with torsion. -/
theorem oneCoboundary_delta_two [∀ i, DeltaRing 2 (X.obj i)]
    (hd : ∀ i : Fin 3, IsDeltaMap 2 (X.δ i).hom.toRingHom) :
    oneCoboundary X (delta 2 x) = (X.δ 2).hom x * (X.δ 0).hom x := by
  refine cup_square_of_quadratic hx (delta 2) (delta 2) (fun i ↦ (hd i).map_delta x) ?_
  intro a b
  rw [delta_add, addCorrection_two, sub_eq_add_neg]

include hx in
/-- Uniform version for the cochains of cosimplicial prism algebras. -/
theorem oneCoboundary_quadraticPrimitive {p : ℕ} [Fact p.Prime] [∀ i, DeltaRing p (X.obj i)]
    (hd : ∀ i : Fin 3, IsDeltaMap p (X.δ i).hom.toRingHom)
    (h₁ : (p : X.obj ⦋1⦌) ∈ Ring.jacobson (X.obj ⦋1⦌))
    (h₂ : (p : X.obj ⦋2⦌) ∈ Ring.jacobson (X.obj ⦋2⦌)) :
    oneCoboundary X (quadraticPrimitive p x) = (X.δ 2).hom x * (X.δ 0).hom x :=
  cup_square_of_quadratic hx (quadraticPrimitive p) (quadraticPrimitive p)
    (fun i ↦ (hd i).map_quadraticPrimitive h₁ x) (quadraticPrimitive_add h₂)

end CommAlgCat
