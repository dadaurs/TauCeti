/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# The module of points of a vector bundle

Let `E` be a quasi-coherent sheaf on a scheme `Y`. The module `x ↦ Γ(Spec A, x^* E)` on the functor
of points of `Y` on perfect rings in which `p = 0` is Cartesian
(`TauCeti.isCartesian_pointModuleFunctor`): for a map of perfect rings `A ⟶ B` and a point
`x : Spec A ⟶ Y`, the sections of the pullback of `x^* E` to `Spec B` are `B ⊗[A] Γ(Spec A, x^* E)`.
If `E` is a vector bundle of rank `r`, then the values are finite projective of rank `r`, so this
module is a vector bundle of rank `r` in the sense of `TauCeti.PointModule.IsVectorBundle`
(`TauCeti.isVectorBundle_pointModuleFunctor`). The scheme `Y` need not be perfect.

## Main declarations

* `TauCeti.isCartesian_pointModuleFunctor`: the module of points of a quasi-coherent sheaf is
  Cartesian.
* `TauCeti.isVectorBundle_pointModuleFunctor`: the module of points of a vector bundle of rank `r`
  is a vector bundle of rank `r`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} {A B : PerfAlg.{u} p}

/-- The value at `x` of the module of points of `E` as the `A`-module of global sections of the
sheaf `x^* E` on `Spec A`. -/
private noncomputable def valueEquiv (E : Y.Modules) (x : Spec A.obj ⟶ Y) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback x).obj E) ≃ₗ[A.obj]
      ((pointModuleFunctor p Y).obj E).value x :=
  let N := (Scheme.Modules.pullback x).obj E
  (N.moduleSpecΓAddEquiv.trans (E.pointModuleValue x)).toLinearEquiv fun r a ↦
    (congrArg (E.pointModuleValue x) (N.moduleSpecΓAddEquiv_smul r a)).trans
      (E.smul_pointModuleValue x r _).symm

/-- **The module of points of a quasi-coherent sheaf is Cartesian**: along a map of perfect rings
`A ⟶ B`, the sections of the pullback of a quasi-coherent sheaf on `Y` to `Spec A` base change to
those of its pullback to `Spec B`. -/
theorem isCartesian_pointModuleFunctor (E : Y.Modules) [E.IsQuasicoherent] :
    ((pointModuleFunctor p Y).obj E).IsCartesian := by
  refine PointModule.isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let M := (Scheme.Modules.pullback x).obj E
  let α : (Scheme.Modules.pullback (Spec.map f.hom)).obj M ⟶ (Scheme.Modules.pullback y).obj E :=
    (Scheme.Modules.pullbackComp (Spec.map f.hom) x).hom.app E ≫
      (Scheme.Modules.pullbackCongr h).hom.app E
  let adj := ModuleCat.extendRestrictScalarsAdj f.hom.hom
  let β := (f.hom.moduleSpecΓPullbackIso M).hom ≫ moduleSpecΓFunctor.map α
  have hβ : ((pointModuleFunctor p Y).obj E).restrict f h =
      (valueEquiv E x).toModuleIso.inv ≫ adj.homEquiv _ _ β ≫
        (ModuleCat.restrictScalars f.hom.hom).map (valueEquiv E y).toModuleIso.hom := by
    refine (Iso.eq_inv_comp _).mpr (ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
    -- `β` sends `1 ⊗ s` to the image of `s` under the restriction map.
    have hs : (Scheme.Modules.moduleSpecΓAddEquiv _ (β ((1 : B.obj) ⊗ₜ[A.obj, f.hom.hom] s))) =
        E.bigSectionsRestrictLE (Spec.map f.hom) h ⊤ ⊤ (by simp) (M.moduleSpecΓAddEquiv s) := by
      refine (α.moduleSpecΓAddEquiv_naturality _).trans (Eq.trans (congrArg (α.app ⊤) ?_)
        (E.bigSectionsRestrictLE_apply _ h ⊤ ⊤ _ _).symm)
      exact (Scheme.Modules.moduleSpecΓAddEquiv_apply _ _).trans
        ((f.hom.moduleSpecΓPullbackIso_hom_one_tmul M s).trans
          (((Spec.map f.hom).pullbackSectionsLE_top M s).symm.trans
            (congrArg _ (M.moduleSpecΓAddEquiv_apply s).symm)))
    exact (E.restrict_pointModuleValue f h _).trans (congrArg (E.pointModuleValue y) hs.symm)
  rw [hβ, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply]
  infer_instance

/-- **The module of points of a vector bundle of rank `r` is a vector bundle of rank `r`.** -/
theorem isVectorBundle_pointModuleFunctor {r : ℕ} (E : FiniteLocallyFreeSheaf Y)
    (hE : ∀ y, E.rank y = r) : ((pointModuleFunctor p Y).obj E.obj).IsVectorBundle r := by
  have hx {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y) :
      Scheme.Modules.isFiniteLocallyFree _ ((Scheme.Modules.pullback x).obj E.obj) :=
    Scheme.Modules.isFiniteLocallyFree_pullback x E.property
  refine ⟨isCartesian_pointModuleFunctor E.obj, fun x ↦ ?_, fun x ↦ ?_, fun x q ↦ ?_⟩
  · have := (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨_, hx x⟩).1
    exact .equiv (valueEquiv E.obj x)
  · have := (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨_, hx x⟩).2
    exact .of_equiv (valueEquiv E.obj x)
  · rw [← Module.rankAtStalk_eq_of_equiv (valueEquiv E.obj x)]
    exact (FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk ⟨_, hx x⟩ q).symm.trans
      ((E.rank_mk_pullback_obj_apply x (hx x) q).trans (hE _))

end TauCeti
#lint
