/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Basic

/-!
# Wedge products of sections of modules on functors of perfect rings

Let `M` be a module on a functor `F` of perfect rings (`TauCeti.PointModule`). Its exterior power
`⋀ʳ M`, as a presheaf of modules on the category of points of `F`, has the value `⋀ʳ M_x` at a point
`x`. This file defines the wedge product `s₁ ∧ ⋯ ∧ sᵣ` of sections of `M`, a section of `⋀ʳ M` with
the value `s₁(x) ∧ ⋯ ∧ sᵣ(x)` at `x`. If `M` is a vector bundle of rank `r`, these are sections of
its determinant line bundle. For the bundles that define a Demazure resolution of a Schubert variety
in the Witt vector affine Grassmannian, they are Plücker coordinates.

## Main declarations

* `TauCeti.PointModule.sectionWedge`: the wedge product of `r` sections.
* `TauCeti.PointModule.eval_sectionWedge`: its values.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Lemma 8.9 (ii).
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {r : ℕ} {A : PerfAlg.{u} p}

/-- The wedge product of `r` sections of a module `M`, a section of the exterior power `⋀ʳ M`. -/
noncomputable def sectionWedge (s : Fin r → M.sections) :
    ((PresheafOfModulesOfCommRing.exteriorPower r).obj M : PointModule F).sections :=
  mkSection (fun _ x ↦ ModuleCat.exteriorPower.mk (M := M.value x) fun k ↦ eval (s k) x)
    fun _ _ f _ y h ↦ by
      rw [restrict_eq_map]
      exact (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk r M _ _).trans <|
        congrArg (ModuleCat.exteriorPower.mk (M := M.value y))
          (funext fun k ↦ (M.restrict_eq_map f h ▸ restrict_eval (s k) f h :))

/-- The value of a wedge product of sections is the wedge product of their values. -/
@[simp]
theorem eval_sectionWedge (s : Fin r → M.sections) (x : F.obj A) :
    eval (sectionWedge s) x =
      ModuleCat.exteriorPower.mk (M := M.value x) fun k ↦ eval (s k) x :=
  eval_mkSection _ _ x

end TauCeti.PointModule
