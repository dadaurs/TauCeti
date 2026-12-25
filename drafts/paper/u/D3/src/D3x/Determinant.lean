/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Localization

/-!
# Exterior powers of vector bundles on functors of perfect rings

Let `M` be a module on a functor `F` of perfect rings (`TauCeti.PointModule`). The value of its
exterior power `⋀ᵐ M` at a point `x` is `⋀ᵐ M_x`, and the transition maps act on each factor of a
wedge. If `M` is a vector bundle of rank `r`, then `⋀ᵐ M` is a vector bundle of rank `r.choose m`;
in particular the determinant `⋀ʳ M` is a line bundle.

## Main declarations

* `TauCeti.PointModule.restrict_exteriorPower_mk`: the transition maps of `⋀ᵐ M` on wedges.
* `TauCeti.PointModule.IsCartesian.exteriorPower`,
  `TauCeti.PointModule.IsVectorBundle.exteriorPower`: exterior powers of Cartesian modules and of
  vector bundles.
* `TauCeti.PointModule.IsVectorBundle.exteriorPower_rank`: the determinant is a line bundle.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B : PerfAlg.{u} p}

/-- The transition maps of an exterior power act on each factor of a wedge. The factors on the
right-hand side are read as elements of the value `M_y`. -/
theorem restrict_exteriorPower_mk (M : PointModule F) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) {m : ℕ} (v : Fin m → M.value x) :
    restrict (F := F) ((PresheafOfModulesOfCommRing.exteriorPower m).obj M) f h
        (ModuleCat.exteriorPower.mk (M := M.value x) v) =
      ModuleCat.exteriorPower.mk (M := M.value y) fun k ↦ M.restrict f h (v k) := by
  simp only [restrict_eq_map]
  exact PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk m M _ v

/-- The exterior powers of a Cartesian module are Cartesian. -/
theorem IsCartesian.exteriorPower (hM : M.IsCartesian) (m : ℕ) :
    IsCartesian (F := F) ((PresheafOfModulesOfCommRing.exteriorPower m).obj M) := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  have hl : IsBaseChange B.obj l := hM.isBaseChange f h rfl fun _ ↦ rfl
  let N : PointModule F := (PresheafOfModulesOfCommRing.exteriorPower m).obj M
  let : Module A.obj (N.value y) := Module.compHom (N.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (N.value y) := .of_compHom _ _ _
  let l' : N.value x →ₗ[A.obj] N.value y := (N.restrict f h).hom
  refine (N.isIso_homEquiv_symm_restrict_iff f h rfl (l := l') fun _ ↦ rfl).mpr ?_
  let e : B.obj ⊗[A.obj] N.value x ≃ₗ[B.obj] N.value y := hl.exteriorPowerEquiv m
  have he :
      e.toLinearMap.restrictScalars A.obj ∘ₗ TensorProduct.mk A.obj B.obj (N.value x) 1 = l' :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
      ((hl.exteriorPowerEquiv_tmul_ιMulti m 1 v).trans (one_smul _ _)).trans
        (restrict_exteriorPower_mk M f h v).symm)
  exact .of_equiv e (LinearMap.congr_fun he)

/-- The exterior powers of a vector bundle are vector bundles. -/
theorem IsVectorBundle.exteriorPower {r : ℕ} (hM : M.IsVectorBundle r) (m : ℕ) :
    IsVectorBundle (F := F) ((PresheafOfModulesOfCommRing.exteriorPower m).obj M) (r.choose m) where
  isCartesian := hM.isCartesian.exteriorPower m
  finite {A} x :=
    have := hM.finite x
    inferInstanceAs (Module.Finite A.obj (⋀[A.obj]^m (M.value x)))
  projective {A} x :=
    have := hM.finite x
    have := hM.projective x
    inferInstanceAs (Module.Projective A.obj (⋀[A.obj]^m (M.value x)))
  rank {A} x q := by
    have := hM.finite x
    have := hM.projective x
    exact (_root_.exteriorPower.rankAtStalk_eq_choose (R := A.obj) (M := M.value x) m q).trans
      (congrArg (·.choose m) (hM.rank x q))

/-- The determinant `⋀ʳ M` of a vector bundle of rank `r` is a line bundle. -/
theorem IsVectorBundle.exteriorPower_rank {r : ℕ} (hM : M.IsVectorBundle r) :
    IsVectorBundle (F := F) ((PresheafOfModulesOfCommRing.exteriorPower r).obj M) 1 := by
  simpa using hM.exteriorPower r

end TauCeti.PointModule
