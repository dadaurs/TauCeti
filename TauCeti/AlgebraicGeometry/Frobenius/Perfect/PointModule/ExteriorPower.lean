/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank

import all TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.ExteriorPower

/-!
# Exterior powers of modules of points

Let `Y` be a scheme and `E` a quasi-coherent `𝒪_Y`-module. The module of points
`x ↦ Γ(Spec A, x^* (⋀ⁿ E))` of the exterior power `⋀ⁿ E` on the functor of points of `Y` on perfect
rings is the `n`-th exterior power of the module of points of `E`
(`TauCeti.pointModuleExteriorPowerIso`): pullback commutes with exterior powers, and over an affine
scheme the sections of an exterior power of a quasi-coherent module are the exterior power of the
sections. In particular the determinant of a vector bundle can be computed on its module of points
(`TauCeti.pointModuleDetIso`).

## Main declarations

* `TauCeti.pointModuleExteriorPowerIso p E n`: the isomorphism, with values given by
  `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleExteriorPowerIso_hom`.
* `TauCeti.pointModuleDetIso p E hE`: the case of the determinant of a vector bundle.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 and Exercise II.5.16.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} (E : Y.Modules) (n : ℕ) {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y)

/-- The map from the exterior power of the value `Γ(Spec A, x^* E)` to the value
`Γ(Spec A, x^* (⋀ⁿ E))`, which sends a wedge of sections of `x^* E` to their wedge product as a
section of `⋀ⁿ x^* E ≅ x^* (⋀ⁿ E)`. -/
private noncomputable def pointExteriorPower :
    (((pointModuleFunctor p Y).obj E).value x).exteriorPower n ⟶
      ((pointModuleFunctor p Y).obj ((Scheme.Modules.exteriorPower n).obj E)).value x :=
  (ModuleCat.restrictScalarsExteriorPowerComparison (Scheme.ΓSpecIso A.obj).inv.hom n).app
      ((Scheme.Modules.sectionsFunctor ⊤).obj ((Scheme.Modules.pullback x).obj E)) ≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso A.obj).inv.hom).map
      (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n ≫
        (Scheme.Modules.sectionsFunctor ⊤).map (E.pullbackExteriorPowerIso x n).inv)

/-- The value of `TauCeti.pointExteriorPower` on a wedge. -/
private theorem pointExteriorPower_mk (a : Fin n → Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    pointExteriorPower E n x
        (ModuleCat.exteriorPower.mk fun k ↦ E.pointModuleValue (p := p) x (a k)) =
      ((Scheme.Modules.exteriorPower n).obj E).pointModuleValue x
        ((E.pullbackExteriorPowerIso x n).inv.app ⊤
          (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n
            (ModuleCat.exteriorPower.mk a))) := by
  rw [pointExteriorPower]
  exact congrArg (fun z ↦ ((Scheme.Modules.exteriorPower n).obj E).pointModuleValue (p := p) x
        ((E.pullbackExteriorPowerIso x n).inv.app ⊤
          (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n z)))
    (ModuleCat.restrictScalarsExteriorPowerComparison_app_mk (Scheme.ΓSpecIso A.obj).inv.hom n _ a)

private instance isIso_pointExteriorPower [E.IsQuasicoherent] :
    IsIso (pointExteriorPower E n x) := by
  have h₁ := ModuleCat.isIso_restrictScalarsExteriorPowerComparison_app_of_bijective
    (Scheme.ΓSpecIso A.obj).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).inv) n
    ((Scheme.Modules.sectionsFunctor ⊤).obj ((Scheme.Modules.pullback x).obj E))
  have h₂ : IsIso (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (Scheme.Modules.bijective_exteriorPowerSections _ (isAffineOpen_top _) n)
  have h₃ : IsIso ((Scheme.Modules.sectionsFunctor ⊤).map (E.pullbackExteriorPowerIso x n).inv) :=
    inferInstance
  exact IsIso.comp_isIso' h₁ (@Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.comp_isIso' h₂ h₃))

variable {x} in
/-- The maps `TauCeti.pointExteriorPower` are compatible with the transition maps. -/
private theorem pointExteriorPower_restrict {B : PerfAlg.{u} p} (f : A ⟶ B) {y : Spec B.obj ⟶ Y}
    (h : Spec.map f.hom ≫ x = y) (a : Fin n → ((pointModuleFunctor p Y).obj E).value x) :
    pointExteriorPower E n y (ModuleCat.exteriorPower.mk
      (M := ((pointModuleFunctor p Y).obj E).value y)
        fun k ↦ ((pointModuleFunctor p Y).obj E).restrict f h (a k)) =
      ((pointModuleFunctor p Y).obj ((Scheme.Modules.exteriorPower n).obj E)).restrict f h
        (pointExteriorPower E n x (ModuleCat.exteriorPower.mk a)) := by
  obtain ⟨a, rfl⟩ := (E.pointModuleValue x).surjective.comp_left a
  have h₁ : (fun k ↦ ((pointModuleFunctor p Y).obj E).restrict f h (E.pointModuleValue x (a k))) =
      fun k ↦ E.pointModuleValue y
        (E.bigSectionsRestrictLE (Spec.map f.hom) h ⊤ ⊤ (by simp) (a k)) :=
    funext fun k ↦ E.restrict_pointModuleValue f h (a k)
  refine (congrArg (fun m ↦ pointExteriorPower E n y (ModuleCat.exteriorPower.mk m)) h₁).trans ?_
  refine Eq.trans ?_ (congrArg _ (pointExteriorPower_mk E n x a)).symm
  refine Eq.trans ?_ (((Scheme.Modules.exteriorPower n).obj E).restrict_pointModuleValue f h _).symm
  rw [E.bigSectionsRestrictLE_pullbackExteriorPowerIso_inv_app_mk]
  exact pointExteriorPower_mk E n y _

/-- **Exterior powers.** For quasi-coherent `E`, the module of points of `⋀ⁿ E` is the `n`-th
exterior power of the module of points of `E`. -/
noncomputable def pointModuleExteriorPowerIso (p : ℕ) (E : Y.Modules) [E.IsQuasicoherent] (n : ℕ) :
    (pointModuleFunctor p Y).obj ((Scheme.Modules.exteriorPower n).obj E) ≅
      (PresheafOfModulesOfCommRing.exteriorPower n).obj ((pointModuleFunctor p Y).obj E) :=
  (PresheafOfModules.isoMk
    (M₁ := (PresheafOfModulesOfCommRing.exteriorPower n).obj ((pointModuleFunctor p Y).obj E))
    (fun X ↦ @asIso _ _ _ _ _ (isIso_pointExteriorPower E n X.unop.unop.val)) fun X Z f ↦ by
      refine ModuleCat.exteriorPower.hom_ext (AlternatingMap.ext fun a ↦ ?_)
      have h := pointExteriorPower_restrict E n f.unop.unop.hom f.unop.unop.map_val a
      simp only [PointModule.restrict_eq_map] at h
      refine Eq.trans (congrArg (pointExteriorPower E n _) ?_) h
      exact PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n _ f a).symm

/-- On values, `TauCeti.pointModuleExteriorPowerIso` carries the wedge product of sections `aₖ` of
`x^* E`, as a section of `⋀ⁿ x^* E ≅ x^* (⋀ⁿ E)`, to the wedge of the `aₖ`. -/
-- Not a simp lemma, since `exteriorPowerSections_mk` rewrites the wedge first.
theorem _root_.AlgebraicGeometry.Scheme.Modules.appAt_pointModuleExteriorPowerIso_hom
    [E.IsQuasicoherent] (a : Fin n → Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt (pointModuleExteriorPowerIso p E n).hom x
        (((Scheme.Modules.exteriorPower n).obj E).pointModuleValue x
          ((E.pullbackExteriorPowerIso x n).inv.app ⊤
            (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n
              (ModuleCat.exteriorPower.mk a)))) =
      ModuleCat.exteriorPower.mk (M := ((pointModuleFunctor p Y).obj E).value x)
        fun k ↦ E.pointModuleValue x (a k) := by
  rw [← pointExteriorPower_mk]
  exact congr($((asIso (pointExteriorPower E n x)).hom_inv_id) _)

/-- **Determinants.** For a vector bundle `E` of rank `r`, the module of points of `det E` is the
`r`-th exterior power of the module of points of `E`. -/
noncomputable def pointModuleDetIso (p : ℕ) (E : FiniteLocallyFreeSheaf Y) {r : ℕ}
    (hE : ∀ y, E.rank y = r) : (pointModuleFunctor p Y).obj E.det.obj ≅
      (PresheafOfModulesOfCommRing.exteriorPower r).obj ((pointModuleFunctor p Y).obj E.obj) :=
  (pointModuleFunctor p Y).mapIso (eqToIso (FiniteLocallyFreeSheaf.det_obj E) ≪≫
    (locallyConstantExteriorPowerIso E.rank hE).app _) ≪≫ pointModuleExteriorPowerIso p E.obj r

end TauCeti
