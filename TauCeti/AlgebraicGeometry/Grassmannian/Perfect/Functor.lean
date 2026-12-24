/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.RingTheory.Perfect.PointModule.UniversalQuotient

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.AffinePoints
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor

/-!
# The points of the relative Grassmannian on perfect rings

Let `E` be a quasi-coherent sheaf on a scheme `X` and `G(k, E)` the relative Grassmannian of finite
locally free quotients of `E` of rank `k`, with structure morphism `π : G(k, E) ⟶ X`. The universal
quotient `π^* E ⟶ Q` on `G(k, E)` gives a morphism from the pullback of the module of points
`x ↦ Γ(Spec A, x^* E)` of `E` to the module of points of `Q`
(`TauCeti.pointModuleGrassmannianQuotientπ`). This file proves that it is the universal quotient of
rank `k` of the module of points of `E`, in the sense of `TauCeti.PointModule.IsUniversalQuotient`:
on perfect rings `A` in which `p = 0`, the points of `G(k, E)` over `x : Spec A ⟶ X` are the
submodules of `Γ(Spec A, x^* E)` whose quotient is finite projective of rank `k`. The scheme `X`
need not be perfect.

So a functor on perfect rings which classifies quotients of rank `k` of a vector bundle can be
compared with a relative Grassmannian, by linear algebra over the test rings.

## Main declarations

* `TauCeti.pointModuleGrassmannianQuotientπ p E k`: the universal quotient on modules of points,
  with values given by
  `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleGrassmannianQuotientπ`.
* `TauCeti.isUniversalQuotient_pointModuleGrassmannianQuotientπ`: its universal property.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Proposition 8.6.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

namespace TauCeti

variable {p : ℕ} {X : Scheme.{u}} {A : PerfAlg.{u} p}

variable (p) (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The projection onto the universal quotient of the relative Grassmannian `G(k, E)`, on modules of
points: a morphism from the pullback of the module of points of `E` to the module of points of the
universal quotient. -/
noncomputable def pointModuleGrassmannianQuotientπ :
    (PointModule.pullback (perfectPointsMap p (E.grassmannianToBase k))).obj
        ((pointModuleFunctor p X).obj E) ⟶
      (pointModuleFunctor p _).obj (E.grassmannianUniversalQuotient k).obj :=
  (pointModuleFunctorPullbackIso p (E.grassmannianToBase k)).hom.app E ≫
    (pointModuleFunctor p _).map (E.grassmannianUniversalQuotientπ k)

variable {p k} (y : Spec A.obj ⟶ E.grassmannian k)

/-- At a point `y` of `G(k, E)`, the projection of `TauCeti.pointModuleGrassmannianQuotientπ` is the
pullback along `y` of the projection onto the universal quotient. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.appAt_pointModuleGrassmannianQuotientπ
    (a : Γ((Modules.pullback (y ≫ E.grassmannianToBase k)).obj E, ⊤)) :
    PointModule.appAt (pointModuleGrassmannianQuotientπ p E k) y
        (E.pointModuleValue (y ≫ E.grassmannianToBase k) a) =
      Modules.pointModuleValue _ y
        (((Modules.pullbackComp y (E.grassmannianToBase k)).inv.app E ≫
          (Modules.pullback y).map (E.grassmannianUniversalQuotientπ k)).app ⊤ a) :=
  (congrArg _ (Hom.appAt_pointModuleFunctorPullbackIso_hom _ E y a)).trans
    (Modules.Hom.appAt_pointModuleFunctor_map _ y _)

/-- The kernel at `y` is the kernel on global sections of the quotient classified by `y`. -/
private theorem appAt_pointModuleGrassmannianQuotientπ_eq_zero_iff
    (a : Γ((Modules.pullback (y ≫ E.grassmannianToBase k)).obj E, ⊤)) :
    PointModule.appAt (pointModuleGrassmannianQuotientπ p E k) y
        (E.pointModuleValue (y ≫ E.grassmannianToBase k) a) = 0 ↔
      ((y ≫ E.grassmannianToBase k).grassmannianClassifiedQuotientπ y rfl).app ⊤ a = 0 := by
  let u := Hom.grassmannianUniversalQuotientPullbackIso (E := E) y rfl
  have hu := Hom.grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom
    (E := E) (g := y ≫ E.grassmannianToBase k) y rfl
  rw [Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp] at hu
  have hinj : Function.Injective (u.hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (u.hom.app ⊤)).injective
  rw [E.appAt_pointModuleGrassmannianQuotientπ, ← hu, EmbeddingLike.map_eq_zero_iff,
    Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact map_eq_zero_iff _ hinj

private theorem appAt_pointModuleGrassmannianQuotientπ_surjective :
    Function.Surjective (PointModule.appAt (pointModuleGrassmannianQuotientπ p E k) y) := by
  have : (Modules.pullback y).IsLeftAdjoint :=
    (Modules.pullbackPushforwardAdjunction y).isLeftAdjoint
  refine Function.Surjective.comp (g := PointModule.appAt ((pointModuleFunctor p _).map
    (E.grassmannianUniversalQuotientπ k)) y) (fun b ↦ ?_) (PointModule.bijective_appAt_hom
      ((pointModuleFunctorPullbackIso p (E.grassmannianToBase k)).app E) y).surjective
  obtain ⟨b, rfl⟩ := (Modules.pointModuleValue _ y).surjective b
  obtain ⟨a, ha⟩ := ((Modules.pullback y).map
    (E.grassmannianUniversalQuotientπ k)).appₗ_surjective_of_epi_of_isAffineOpen ⊤
      (isAffineOpen_top _) b
  exact ⟨Modules.pointModuleValue _ y a, (Modules.Hom.appAt_pointModuleFunctor_map _ y a).trans
    (congrArg _ ((Modules.Hom.appₗ_apply _ _ a).symm.trans ha))⟩

omit [E.IsQuasicoherent] in
/-- A point of the Grassmannian of the `A`-module of values at `x` is a point of the Grassmannian of
the `Γ(Spec A, 𝒪)`-module `Γ(Spec A, x^* E)`. -/
private theorem exists_grassmannian_pointModuleValue_mem_iff (x : Spec A.obj ⟶ X)
    (P : Module.Grassmannian A.obj (((pointModuleFunctor p X).obj E).value x) k) :
    ∃ P' : Module.Grassmannian Γ(Spec A.obj, ⊤) Γ((Modules.pullback x).obj E, ⊤) k,
      ∀ a, a ∈ P'.toSubmodule ↔ E.pointModuleValue x a ∈ P.toSubmodule := by
  let : Algebra A.obj Γ(Spec A.obj, ⊤) := (Scheme.ΓSpecIso A.obj).inv.hom.toAlgebra
  let : Module A.obj Γ((Modules.pullback x).obj E, ⊤) :=
    Module.compHom _ (Scheme.ΓSpecIso A.obj).inv.hom
  have : IsScalarTower A.obj Γ(Spec A.obj, ⊤) Γ((Modules.pullback x).obj E, ⊤) :=
    .of_compHom _ _ _
  let f : ((pointModuleFunctor p X).obj E).value x ≃ₗ[A.obj] Γ((Modules.pullback x).obj E, ⊤) :=
    (E.pointModuleValue x).symm.toLinearEquiv fun r a ↦ by
      obtain ⟨a, rfl⟩ := (E.pointModuleValue x).surjective a
      rw [Modules.smul_pointModuleValue, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      rfl
  -- The isomorphism `f` is a base change along `A ≅ Γ(Spec A, 𝒪)`.
  have hA : Function.Surjective (algebraMap A.obj Γ(Spec A.obj, ⊤)) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).inv).surjective
  have hf : IsBaseChange Γ(Spec A.obj, ⊤) f.toLinearMap := .of_surjective_algebraMap hA f.bijective
  refine ⟨hf.equiv.grassmannianCongr (P.baseChange _), fun a ↦ ?_⟩
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, Module.Grassmannian.toSubmodule_baseChange,
    ← hf.span_image_eq_map_baseChange, ← Submodule.restrictScalars_mem A.obj,
    Submodule.restrictScalars_span _ _ hA, Submodule.span_image, Submodule.span_eq]
  exact Submodule.mem_map_equiv (e := f) _

variable (p k) in
/-- **The relative Grassmannian on perfect rings.** The projection onto the universal quotient of
`G(k, E)`, on modules of points, is the universal quotient of rank `k` of the module of points of
`E`. -/
theorem isUniversalQuotient_pointModuleGrassmannianQuotientπ :
    PointModule.IsUniversalQuotient (pointModuleGrassmannianQuotientπ p E k) k where
  isVectorBundle := isVectorBundle_pointModuleFunctor _ (E.rank_grassmannianUniversalQuotient k)
  surjective := appAt_pointModuleGrassmannianQuotientπ_surjective E
  existsUnique {A} (x : Spec A.obj ⟶ X) P := by
    obtain ⟨P', hP'⟩ := exists_grassmannian_pointModuleValue_mem_iff E x P
    have hx : (perfectPoints p X).map (𝟙 A) x = x := by simp
    have key {y : Spec A.obj ⟶ E.grassmannian k} (hy : y ≫ E.grassmannianToBase k = x) (h)
        (a : Γ((Modules.pullback x).obj E, ⊤)) :
        PointModule.appAt (pointModuleGrassmannianQuotientπ p E k) y
          (((pointModuleFunctor p X).obj E).restrict (𝟙 A) h (E.pointModuleValue x a)) = 0 ↔
        a ∈ LinearMap.ker ((x.grassmannianClassifiedQuotientπ y hy).appₗ ⊤) := by
      subst hy
      rw [LinearMap.mem_ker, Modules.Hom.appₗ_apply]
      exact (Eq.congr_left (congrArg _ (PointModule.restrict_id _ _ hx _))).trans
        (appAt_pointModuleGrassmannianQuotientπ_eq_zero_iff E y a)
    refine (existsUnique_congr fun y ↦ ?_).mp
      (x.existsUnique_ker_appₗ_grassmannianClassifiedQuotientπ_eq E P')
    refine ⟨fun ⟨hy, H⟩ ↦ ⟨hx.trans hy.symm, fun m ↦ ?_⟩,
      fun ⟨h, H⟩ ↦ ⟨(hx.symm.trans h).symm, Submodule.ext fun a ↦ ?_⟩⟩
    · obtain ⟨a, rfl⟩ := (E.pointModuleValue x).surjective m
      rw [key hy, H, hP']
    · rw [← key _ h, hP', H]

end TauCeti
