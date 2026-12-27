/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Semilinear maps on scalar extensions of algebra diagrams

Given a commuting square of base rings and a transformation of underlying
ring diagrams lying over the top arrow, extend scalars along the two
vertical arrows. The resulting map lies over the bottom arrow and acts
on both factors of a pure tensor. This includes extension of scalars by a
Frobenius lift in the presence of semilinear Frobenius actions.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R' S'] {C : Type*} [Category* C]
  {X : C ⥤ CommAlgCat.{u} R} {Y : C ⥤ CommAlgCat.{u} R'}

local notation "L" => extendScalars R S
local notation "K" => extendScalars R' S'

variable (f : R →+* R') (g : S →+* S')
  (h : g.comp (algebraMap R S) = (algebraMap R' S').comp f)
  (a : X ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⟶
    Y ⋙ forget₂ (CommAlgCat.{u} R') CommRingCat.{u})
  (ha : ∀ i, ((a.app i).hom : X.obj i →+* Y.obj i).comp (algebraMap R (X.obj i)) =
    (algebraMap R' (Y.obj i)).comp f)


/-- Scalar extension of a semilinear map of algebra diagrams. -/
@[expose] def extendScalarsTwist :
    (X ⋙ (L)) ⋙ forget₂ (CommAlgCat.{u} S) CommRingCat.{u} ⟶
      (Y ⋙ (K)) ⋙ forget₂ (CommAlgCat.{u} S') CommRingCat.{u} where
  app i := CommRingCat.ofHom (Algebra.TensorProduct.mapRingHom f g
    ((a.app i).hom : X.obj i →+* Y.obj i) h (ha i))
  naturality i j u := by
    have hu (x : X.obj i) :
        (a.app j).hom ((X.map u).hom x) = (Y.map u).hom ((a.app i).hom x) := by
      exact ConcreteCategory.congr_hom (a.naturality u) x
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    let w := fun i ↦ Algebra.TensorProduct.mapRingHom
      (T := X.obj i) (T' := Y.obj i) f g
      ((a.app i).hom : X.obj i →+* Y.obj i) h (ha i)
    change w j (((L).map (X.map u)).hom z) = ((K).map (Y.map u)).hom (w i z)
    unfold w
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul s x =>
      rw [extendScalars_map_hom, extendScalars_map_hom, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.mapRingHom_tmul, Algebra.TensorProduct.mapRingHom_tmul,
        Algebra.TensorProduct.map_tmul, hu]
      rfl

theorem extendScalarsTwist_tmul (i : C) (s : S) (x : X.obj i) :
    ((extendScalarsTwist f g h a ha).app i).hom (s ⊗ₜ[R] x) =
      g s ⊗ₜ[R'] (show Y.obj i from (a.app i).hom x) :=
  Algebra.TensorProduct.mapRingHom_tmul (T := X.obj i) (T' := Y.obj i) f g
    ((a.app i).hom : X.obj i →+* Y.obj i) h (ha i) s x

theorem extendScalarsTwist_comp_algebraMap (i : C) :
    (((extendScalarsTwist f g h a ha).app i).hom :
        (X ⋙ (L)).obj i →+* (Y ⋙ (K)).obj i).comp (algebraMap S ((X ⋙ (L)).obj i)) =
      (algebraMap S' ((Y ⋙ (K)).obj i)).comp g :=
  Algebra.TensorProduct.mapRingHom_comp_includeLeftRingHom
    (T := X.obj i) (T' := Y.obj i) f g
    ((a.app i).hom : X.obj i →+* Y.obj i) h (ha i)

end CommAlgCat
