/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Pullback
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Localization

/-!
# Exterior powers of modules on functors of perfect rings

Let `M` be a module on a functor `F` of perfect rings (`TauCeti.PointModule`). The value of its
exterior power `⋀ᵐ M`, a presheaf of modules on the category of points of `F`, at a point `x` is
`⋀ᵐ M_x`, and the transition maps act on each factor of a wedge. If `M` is a vector bundle of rank
`r`, then `⋀ᵐ M` is a vector bundle of rank `r.choose m`; in particular the determinant `⋀ʳ M` is a
line bundle. Since exterior powers are formed value by value, they commute with pullback along maps
of functors.

Sections `s₁, …, sᵣ` of `M` have a wedge product `s₁ ∧ ⋯ ∧ sᵣ`, a section of `⋀ʳ M` with the value
`s₁(x) ∧ ⋯ ∧ sᵣ(x)` at `x`. For the bundles that define a Demazure resolution of a Schubert variety
in the Witt vector affine Grassmannian, these are Plücker coordinates.

## Main declarations

* `TauCeti.PointModule.restrict_exteriorPower_mk`: the transition maps of `⋀ᵐ M` on wedges.
* `TauCeti.PointModule.IsCartesian.exteriorPower`,
  `TauCeti.PointModule.IsVectorBundle.exteriorPower`: exterior powers of Cartesian modules and of
  vector bundles.
* `TauCeti.PointModule.IsVectorBundle.exteriorPower_rank`: the determinant is a line bundle.
* `TauCeti.PointModule.sectionWedge`, `TauCeti.PointModule.eval_sectionWedge`: the wedge product of
  `r` sections, and its values.
* `TauCeti.PointModule.pullbackExteriorPowerIso`: the isomorphism `η^* ⋀ⁿ M ≅ ⋀ⁿ η^* M`. It is the
  identity on wedges (`TauCeti.PointModule.appAt_pullbackExteriorPowerIso_hom_mk`,
  `TauCeti.PointModule.appAt_pullbackExteriorPowerIso_inv_mk`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Lemma 8.9 (ii).
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B : PerfAlg.{u} p}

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

/-! ### Wedge products of sections -/

/-- The wedge product of `r` sections of a module `M`, a section of the exterior power `⋀ʳ M`. -/
noncomputable def sectionWedge {r : ℕ} (s : Fin r → M.sections) :
    ((PresheafOfModulesOfCommRing.exteriorPower r).obj M : PointModule F).sections :=
  mkSection (fun _ x ↦ ModuleCat.exteriorPower.mk (M := M.value x) fun k ↦ eval (s k) x)
    fun _ _ f _ y h ↦ (restrict_exteriorPower_mk M f h _).trans <|
      congrArg (ModuleCat.exteriorPower.mk (M := M.value y))
        (funext fun k ↦ restrict_eval (s k) f h)

/-- The value of a wedge product of sections is the wedge product of their values. -/
@[simp]
theorem eval_sectionWedge {r : ℕ} (s : Fin r → M.sections) (x : F.obj A) :
    eval (sectionWedge s) x =
      ModuleCat.exteriorPower.mk (M := M.value x) fun k ↦ eval (s k) x :=
  eval_mkSection _ _ x

/-! ### Pullback -/

/-- Pullback of modules along a map of functors commutes with exterior powers. -/
noncomputable def pullbackExteriorPowerIso (η : F ⟶ G) (M : PointModule G) (n : ℕ) :
    (pullback η).obj ((PresheafOfModulesOfCommRing.exteriorPower n).obj M) ≅
      (PresheafOfModulesOfCommRing.exteriorPower n).obj ((pullback η).obj M) :=
  (asIso ((PresheafOfModules.pushforwardExteriorPowerComparison
    (F := (NatTrans.mapElements η).op) (S := pointRing F) (R := pointRing G) (𝟙 _) n).app M)).symm

variable (η : F ⟶ G) (M : PointModule G) (n : ℕ) (x : F.obj A) (a : Fin n → M.value (η.app A x))

/-- The inverse of `TauCeti.PointModule.pullbackExteriorPowerIso` is the identity on wedges. -/
@[simp]
theorem appAt_pullbackExteriorPowerIso_inv_mk :
    appAt (pullbackExteriorPowerIso η M n).inv x
        (ModuleCat.exteriorPower.mk (M := ((pullback η).obj M).value x) a) =
      ModuleCat.exteriorPower.mk (M := M.value (η.app A x)) a :=
  PresheafOfModules.pushforwardExteriorPowerComparison_app_app_mk
    (F := (NatTrans.mapElements η).op) (S := pointRing F) (R := pointRing G) (𝟙 _) n M
    (.op (.op (F.elementsMk A x))) a

/-- The isomorphism `TauCeti.PointModule.pullbackExteriorPowerIso` is the identity on wedges. -/
@[simp]
theorem appAt_pullbackExteriorPowerIso_hom_mk :
    appAt (pullbackExteriorPowerIso η M n).hom x
        (ModuleCat.exteriorPower.mk (M := M.value (η.app A x)) a) =
      ModuleCat.exteriorPower.mk (M := ((pullback η).obj M).value x) a := by
  refine (appEquiv (pullbackExteriorPowerIso η M n).symm x).injective ?_
  refine Eq.trans ?_ (appAt_pullbackExteriorPowerIso_inv_mk η M n x a).symm
  exact congr(appAt $((pullbackExteriorPowerIso η M n).hom_inv_id) x _)

end TauCeti.PointModule
