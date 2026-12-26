/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.Pow

/-!
# Linear functionals on the values of Cartesian modules

Let `M` be a Cartesian module on a functor `F` from perfect rings in which `p = 0` to types, for
instance a vector bundle, and let `x ∈ F(A)`. A linear functional on the value `M_x` extends by
linearity to the values of `M` at the images of `x` over all perfect rings over `A`. The extensions
are compatible with the transition maps. So a natural family of elements of these values gives
natural families of elements of the rings, and questions on sections of vector bundles are reduced
to functions. If `M_x` is projective, then the linear functionals on `M_x` also detect over which
rings two elements of `M_x` become equal.

## Main results

* `TauCeti.PointModule.IsCartesian.exists_natural_dual`: the compatible extensions of a linear
  functional on a value of a Cartesian module.
* `TauCeti.PointModule.IsCartesian.restrict_eq_restrict_iff`: linear functionals detect where two
  elements of a projective value agree.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {A B : PerfAlg.{u} p}

/-- A linear functional on the value `M_x` of a Cartesian module at a point `x ∈ F(A)` extends to
linear functionals on the values at the images of `x` over all perfect rings over `A`, compatibly
with the transition maps. -/
theorem IsCartesian.exists_natural_dual {M : PointModule F} (hM : M.IsCartesian) {x : F.obj A}
    (l : Module.Dual A.obj (M.value x)) :
    ∃ L : ∀ (T : PerfAlg.{u} p) (φ : A ⟶ T), Module.Dual T.obj (M.value (F.map φ x)),
      (∀ T φ m, L T φ (M.restrict φ rfl m) = φ.hom.hom (l m)) ∧
        ∀ (T T' : PerfAlg.{u} p) (φ : A ⟶ T) (g : T ⟶ T') (m : M.value (F.map φ x)),
          L T' (φ ≫ g) (M.restrict g (by simp) m) = g.hom.hom (L T φ m) := by
  choose L hL hL' using fun (T : PerfAlg.{u} p) (φ : A ⟶ T) ↦
    hM.existsUnique_linearMap_restrict (M := 𝟙_ (PointModule F)) φ (rfl : F.map φ x = _) l
  refine ⟨L, fun T φ m ↦ (hL T φ m).trans (restrict_unit φ rfl _), fun T T' φ g m ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ'⟩ := hM.exists_linearMap_restrict_comp g (rfl : F.map φ x = _)
    (z := F.map (φ ≫ g) x) (by simp) rfl (hL T φ)
  obtain rfl := hL' T' (φ ≫ g) ψ hψ'
  exact (hψ m).trans (restrict_unit g _ _)

/-- **Linear functionals detect where two elements of a value agree.** Let `M` be a Cartesian module
on `F` with projective value at `x ∈ F(A)`. Two elements of this value have the same image under the
transition map along `f : A ⟶ B` if and only if their images under all linear functionals agree in
`B`. -/
theorem IsCartesian.restrict_eq_restrict_iff {M : PointModule F} (hM : M.IsCartesian)
    (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y)
    [Module.Projective A.obj (M.value x)] {a b : M.value x} :
    M.restrict f h a = M.restrict f h b ↔
      ∀ φ : Module.Dual A.obj (M.value x), f.hom.hom (φ a) = f.hom.hom (φ b) := by
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  have hl : IsBaseChange B.obj l := hM.isBaseChange f h rfl fun _ ↦ rfl
  have key : l a = l b ↔ (1 : B.obj) ⊗ₜ[A.obj] a = (1 : B.obj) ⊗ₜ[A.obj] b := by
    rw [← hl.equiv.injective.eq_iff, hl.equiv_tmul, hl.equiv_tmul, one_smul, one_smul]
  refine key.trans ⟨fun H φ ↦ ?_, fun H ↦ Module.Dual.eq_of_baseChange_eq fun φ ↦ ?_⟩
  · exact (φ.baseChange_apply_one_tmul a).symm.trans
      (congr(φ.baseChange B.obj $H).trans (φ.baseChange_apply_one_tmul b))
  · exact (φ.baseChange_apply_one_tmul a).trans
      ((H φ).trans (φ.baseChange_apply_one_tmul b).symm)

end TauCeti.PointModule
