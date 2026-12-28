/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueHom

/-!
# Direct sums of ordinary gauge diagrams

The homogeneous pieces are direct sums and both operators act coordinatewise.
The universal property is valid for any small index set.
-/

public noncomputable section

universe u v

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type u} [CommRing W] {p : ℕ} {J : Type} (D : J → Diagram.{u, v} W p)

/-- The direct sum of gauge diagrams in each filtration index. -/
abbrev sum : Diagram.{u, v} W p where
  M i := ⨁ j, (D j).M i
  t i := lmap fun j ↦ (D j).t i
  u i := lmap fun j ↦ (D j).u i
  tu i x := DirectSum.ext fun j ↦ by rw [lmap_apply, lmap_apply, tu, DirectSum.smul_apply]
  ut i x := DirectSum.ext fun j ↦ by rw [lmap_apply, lmap_apply, ut, DirectSum.smul_apply]

variable [DecidableEq J]

/-- Canonical inclusion of a summand. -/
def sumIncl (j : J) : Hom (D j) (sum D) where
  map i := lof W J (fun k ↦ (D k).M i) j
  down i x := (lmap_lof (fun k ↦ (D k).t i) j x).symm
  up i x := (lmap_lof (fun k ↦ (D k).u i) j x).symm

theorem sumIncl_apply (j : J) (i : ℤ) (x : (D j).M i) :
    (sumIncl D j).map i x = lof W J (fun k ↦ (D k).M i) j x := by rfl

variable {D} {E : Diagram.{u, v} W p}

/-- A compatible family out of the summands induces a map out of the sum. -/
def sumDesc (f : ∀ j, Hom (D j) E) : Hom (sum D) E where
  map i := toModule W J _ fun j ↦ (f j).map i
  down i x := by
    change toModule W J _ (fun j ↦ (f j).map i) (lmap (fun j ↦ (D j).t i) x) = _
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      rw [← lof_eq_of W, lmap_lof, toModule_lof, toModule_lof, Hom.down]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  up i x := by
    change toModule W J _ (fun j ↦ (f j).map (i + 1)) (lmap (fun j ↦ (D j).u i) x) = _
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      rw [← lof_eq_of W, lmap_lof, toModule_lof, toModule_lof, Hom.up]
    | add _ _ hx hy => simp only [map_add, hx, hy]

theorem sumDesc_lof (f : ∀ j, Hom (D j) E) (i : ℤ) (j : J) (x : (D j).M i) :
    (sumDesc f).map i (lof W J (fun k ↦ (D k).M i) j x) = (f j).map i x :=
  toModule_lof W (φ := fun k ↦ (f k).map i) j x

/-- Restriction to the individual summands. -/
def sumRestrict (f : Hom (sum D) E) (j : J) : Hom (D j) E where
  map i := (f.map i).comp ((sumIncl D j).map i)
  down i x := by rw [LinearMap.comp_apply, Hom.down, Hom.down, LinearMap.comp_apply]
  up i x := by rw [LinearMap.comp_apply, Hom.up, Hom.up, LinearMap.comp_apply]

theorem sumRestrict_apply (f : Hom (sum D) E) (j : J) (i : ℤ) (x : (D j).M i) :
    (sumRestrict f j).map i x = f.map i (lof W J (fun k ↦ (D k).M i) j x) := by rfl

/-- The direct sum is a coproduct of ordinary gauge diagrams. -/
def sumHomEquiv (D : J → Diagram.{u, v} W p) (E : Diagram.{u, v} W p) :
    Hom (sum D) E ≃ ∀ j, Hom (D j) E where
  toFun := sumRestrict
  invFun := sumDesc
  left_inv f := by
    apply Hom.ext
    funext i
    apply DirectSum.linearMap_ext W
    intro j
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, sumDesc_lof, sumRestrict_apply, LinearMap.comp_apply]
  right_inv f := by
    funext j
    apply Hom.ext
    funext i
    apply LinearMap.ext
    intro x
    rw [sumRestrict_apply, sumDesc_lof]

theorem sumHomEquiv_apply (f : Hom (sum D) E) (j : J) :
    sumHomEquiv D E f j = sumRestrict f j := by rfl

end TauCeti.Prismatic.Gauge.Diagram
