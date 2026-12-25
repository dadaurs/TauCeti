/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections

import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Sites.Big.Pullback
import TauCeti.RingTheory.Perfect.PointModule.Hom

/-!
# Pullback of modules of points

Let `g : Y' ⟶ Y` be a morphism of schemes and `E` an `𝒪_Y`-module. The module of points
`y ↦ Γ(Spec A, y^* g^* E)` of `g^* E` is the pullback, along the map of functors of points
`y ↦ y ≫ g`, of the module of points `x ↦ Γ(Spec A, x^* E)` of `E`, through the canonical
isomorphisms `(y ≫ g)^* E ≅ y^* g^* E`. This is natural in `E`
(`TauCeti.pointModuleFunctorPullbackIso`), and it is compatible with pullback of local sections and,
if `Y` and `Y'` are perfect, with the identification of global sections with the sections of the
module of points. The isomorphism itself exists for all schemes.

## Main declarations

* `TauCeti.pointModuleFunctorPullbackIso p g`: the natural isomorphism, with values given by
  `AlgebraicGeometry.Scheme.Hom.appAt_pointModuleFunctorPullbackIso_hom`.
* `AlgebraicGeometry.Scheme.Hom.appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE`,
  `AlgebraicGeometry.Scheme.Hom.appAt_pointModuleFunctorPullbackIso_hom_eval`: its effect on
  pullbacks of local sections and on global sections.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

variable {p : ℕ} {Y Y' : Scheme.{u}}

section Value

variable (g : Y' ⟶ Y) (E : Y.Modules) {A : PerfAlg.{u} p} (y : Spec A.obj ⟶ Y')

/-- The identification `(y ≫ g)^* E ≅ y^* g^* E` on global sections, as an additive identification
of the values at `y ≫ g` and at `y` of the modules of points of `E` and of `g^* E`. -/
private noncomputable def pullbackValueAddEquiv :
    ((pointModuleFunctor p Y).obj E).value (y ≫ g) ≃+
      ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E)).value y :=
  ((E.pointModuleValue (y ≫ g)).symm.trans (Scheme.Modules.sectionsLinearEquiv
    ((Scheme.Modules.pullbackComp y g).symm.app E) ⊤).toAddEquiv).trans
      (((Scheme.Modules.pullback g).obj E).pointModuleValue y)

private theorem pullbackValueAddEquiv_pointModuleValue
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    pullbackValueAddEquiv g E y (E.pointModuleValue (p := p) (A := A) (y ≫ g) a) =
      ((Scheme.Modules.pullback g).obj E).pointModuleValue y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) := by
  simp [pullbackValueAddEquiv]

/-- The identification of values `TauCeti.pullbackValueAddEquiv` is linear. -/
private noncomputable def pullbackValueEquiv :
    ((pointModuleFunctor p Y).obj E).value (y ≫ g) ≃ₗ[A.obj]
      ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E)).value y where
  toAddEquiv := pullbackValueAddEquiv g E y
  map_smul' r a := by
    obtain ⟨a, rfl⟩ := (E.pointModuleValue (y ≫ g)).surjective a
    rw [Scheme.Modules.smul_pointModuleValue]
    refine (pullbackValueAddEquiv_pointModuleValue g E y _).trans ?_
    rw [Scheme.Modules.Hom.app_smul, ← Scheme.Modules.smul_pointModuleValue,
      ← pullbackValueAddEquiv_pointModuleValue]
    rfl

private theorem pullbackValueEquiv_pointModuleValue
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    pullbackValueEquiv g E y (E.pointModuleValue (p := p) (A := A) (y ≫ g) a) =
      ((Scheme.Modules.pullback g).obj E).pointModuleValue y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) :=
  pullbackValueAddEquiv_pointModuleValue g E y a

variable {y} in
private theorem pullbackValueEquiv_restrict {B : PerfAlg.{u} p} (f : A ⟶ B)
    {z : Spec B.obj ⟶ Y'} (h : Spec.map f.hom ≫ y = z) (h' : Spec.map f.hom ≫ y ≫ g = z ≫ g)
    (a : ((pointModuleFunctor p Y).obj E).value (y ≫ g)) :
    pullbackValueEquiv g E z (((pointModuleFunctor p Y).obj E).restrict f h' a) =
      ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E)).restrict f h
        (pullbackValueEquiv g E y a) := by
  obtain ⟨a, rfl⟩ := (E.pointModuleValue (y ≫ g)).surjective a
  let E' := (Scheme.Modules.pullback g).obj E
  let b := ((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a
  have h₁ : pullbackValueEquiv g E z (E.pointModuleValue (z ≫ g)
      (E.bigSectionsRestrictLE (Spec.map f.hom) h' ⊤ ⊤ (by simp) a)) =
        E'.pointModuleValue z (E'.bigSectionsRestrictLE (Spec.map f.hom) h ⊤ ⊤ (by simp) b) :=
    (pullbackValueEquiv_pointModuleValue g E z _).trans (congrArg _
      (Scheme.Modules.bigSectionsRestrictLE_pullbackComp_inv_app g E _ h ⊤ ⊤ (by simp) a).symm)
  exact (congrArg _ (E.restrict_pointModuleValue f h' a)).trans (h₁.trans
    ((E'.restrict_pointModuleValue f h b).symm.trans
      (congrArg _ (pullbackValueEquiv_pointModuleValue g E y a).symm)))

variable {E} in
private theorem pullbackValueEquiv_naturality {E' : Y.Modules} (φ : E ⟶ E')
    (a : ((pointModuleFunctor p Y).obj E).value (y ≫ g)) :
    pullbackValueEquiv g E' y (PointModule.appAt ((pointModuleFunctor p Y).map φ) (y ≫ g) a) =
      PointModule.appAt ((pointModuleFunctor p Y').map ((Scheme.Modules.pullback g).map φ)) y
        (pullbackValueEquiv g E y a) := by
  obtain ⟨a, rfl⟩ := (E.pointModuleValue (y ≫ g)).surjective a
  rw [Scheme.Modules.Hom.appAt_pointModuleFunctor_map, pullbackValueEquiv_pointModuleValue,
    pullbackValueEquiv_pointModuleValue,
    Scheme.Modules.Hom.appAt_pointModuleFunctor_map]
  exact congrArg _ congr($((Scheme.Modules.pullbackComp y g).inv.naturality φ).app ⊤ a)

/-- The isomorphism of `TauCeti.pointModuleFunctorPullbackIso` for one module `E`. -/
private noncomputable def pullbackObjIso (p : ℕ) :
    (PointModule.pullback (perfectPointsMap p g)).obj ((pointModuleFunctor p Y).obj E) ≅
      (pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E) :=
  PointModule.isoMk (fun _ y ↦ pullbackValueEquiv g E y)
    fun _ _ f _ z h a ↦ (congrArg (pullbackValueEquiv g E z)
      (PointModule.restrict_pullback (perfectPointsMap p g) _ f h a)).trans
        (pullbackValueEquiv_restrict g E f h _ a)

private theorem appAt_pullbackObjIso_hom (a : ((pointModuleFunctor p Y).obj E).value (y ≫ g)) :
    PointModule.appAt (pullbackObjIso g E p).hom y a = pullbackValueEquiv g E y a := by
  rw [pullbackObjIso]
  exact PointModule.appAt_isoMk_hom
    (M := (PointModule.pullback (perfectPointsMap p g)).obj ((pointModuleFunctor p Y).obj E))
    (fun _ y ↦ pullbackValueEquiv g E y) _ y a

end Value

/-- **Pullback.** For `g : Y' ⟶ Y`, the module of points of `g^* E` is the pullback of the module of
points of `E` along the map of functors of points given by `g`, naturally in the `𝒪_Y`-module `E`.
At a point `y : Spec A ⟶ Y'` it is the identification `(y ≫ g)^* E ≅ y^* g^* E`
(`AlgebraicGeometry.Scheme.Hom.appAt_pointModuleFunctorPullbackIso_hom`). -/
noncomputable def pointModuleFunctorPullbackIso (p : ℕ) (g : Y' ⟶ Y) :
    pointModuleFunctor p Y ⋙ PointModule.pullback (perfectPointsMap p g) ≅
      Scheme.Modules.pullback g ⋙ pointModuleFunctor p Y' :=
  NatIso.ofComponents (fun E ↦ pullbackObjIso g E p) fun φ ↦
    PointModule.hom_ext fun _ y a ↦ (appAt_pullbackObjIso_hom g _ y _).trans
      ((pullbackValueEquiv_naturality g y φ a).trans
        (congrArg _ (appAt_pullbackObjIso_hom g _ y a).symm))

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti

variable {p : ℕ} {Y Y' : Scheme.{u}} {A : PerfAlg.{u} p} (g : Y' ⟶ Y) (E : Y.Modules)
  (y : Spec A.obj ⟶ Y')

/-- The value of the pullback isomorphism at a point `y` is the identification
`(y ≫ g)^* E ≅ y^* g^* E`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (E.pointModuleValue (p := p) (A := A) (y ≫ g) a) =
      ((Scheme.Modules.pullback g).obj E).pointModuleValue y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) :=
  (appAt_pullbackObjIso_hom g E y _).trans (pullbackValueEquiv_pointModuleValue g E y a)

/-- The pullback isomorphism carries pullbacks of local sections of `E` to pullbacks of their
pullbacks to `Y'`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE {U : Y.Opens} {U' : Y'.Opens}
    (hU : U' ≤ g ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U') (hy' : ⊤ ≤ (y ≫ g) ⁻¹ᵁ U) (s : Γ(E, U)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (E.pointModuleValue (p := p) (A := A) (y ≫ g) ((y ≫ g).pullbackSectionsLE E U ⊤ hy' s)) =
      ((Scheme.Modules.pullback g).obj E).pointModuleValue y
        (y.pullbackSectionsLE _ U' ⊤ hy (g.pullbackSectionsLE E U U' hU s)) := by
  rw [appAt_pointModuleFunctorPullbackIso_hom, Scheme.Hom.pullbackSectionsLE_comp _ _ _ _ _ hU hy]

/-- On sections, the pullback isomorphism is the pullback of sections: the value at `y ≫ g` of the
section given by `s` is carried to the value at `y` of the section given by `g^* s`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom_eval [Fact p.Prime] [Y.IsPerfect p]
    [Y'.IsPerfect p] (s : Γ(E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) (y ≫ g)) =
      PointModule.eval
        ((((Scheme.Modules.pullback g).obj E).pointModuleSectionsEquiv (p := p)).symm
          (g.pullbackSections E ⊤ s)) y := by
  have h := appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE (p := p) g E y (U := ⊤)
    (U' := ⊤) le_top le_top le_top s
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Hom.pullbackSectionsLE_top] at h
  exact (congrArg _ (E.eval_pointModuleSectionsEquiv_symm s (y ≫ g))).trans
    (h.trans (Scheme.Modules.eval_pointModuleSectionsEquiv_symm _ _ y).symm)

end AlgebraicGeometry.Scheme.Hom
