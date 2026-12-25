/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.Pow

/-!
# Linear functionals on the values of Cartesian modules

Let `M` be a Cartesian module on a functor `F` from perfect rings in which `p = 0` to types, for
instance a vector bundle, and let `x ∈ F(A)`. A linear functional on the value `M_x` extends by
linearity to the values of `M` at the images of `x` over all perfect rings over `A`. The extensions
are compatible with the transition maps. So a natural family of elements of these values gives
natural families of elements of the rings, and questions on sections of vector bundles are reduced
to functions.

## Main results

* `TauCeti.PointModule.IsCartesian.exists_natural_dual`: the compatible extensions of a linear
  functional on a value of a Cartesian module.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {A : PerfAlg.{u} p}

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

end TauCeti.PointModule
