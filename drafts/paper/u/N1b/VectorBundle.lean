/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} {A B : PerfAlg.{u} p}

/-- For a ring map `f : A ⟶ B`, a base change `M → N` for the rings of global functions of `Spec A`
and `Spec B` is a base change for the rings `A` and `B`. -/
private theorem isBaseChange_restrictScalars_ΓSpecIso {A B : CommRingCat.{u}} (f : A ⟶ B)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module Γ(Spec A, ⊤) M]
    [Module Γ(Spec B, ⊤) N] :
    letI : Algebra Γ(Spec A, ⊤) Γ(Spec B, ⊤) := (Spec.map f).appTop.hom.toAlgebra
    letI : Algebra A B := f.hom.toAlgebra
    letI : Algebra A Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv.hom.toAlgebra
    letI : Algebra B Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).inv.hom.toAlgebra
    ∀ [Module Γ(Spec A, ⊤) N] [Module A M] [Module B N] [Module A N]
      [IsScalarTower Γ(Spec A, ⊤) Γ(Spec B, ⊤) N] [IsScalarTower A Γ(Spec A, ⊤) M]
      [IsScalarTower B Γ(Spec B, ⊤) N] [IsScalarTower A B N] [IsScalarTower A Γ(Spec A, ⊤) N]
      {φ : M →ₗ[Γ(Spec A, ⊤)] N}, IsBaseChange Γ(Spec B, ⊤) φ →
        IsBaseChange B (φ.restrictScalars A) := by
  let : Algebra Γ(Spec A, ⊤) Γ(Spec B, ⊤) := (Spec.map f).appTop.hom.toAlgebra
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra A Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv.hom.toAlgebra
  let : Algebra B Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).inv.hom.toAlgebra
  intro _ _ _ _ _ _ _ _ _ _ hφ
  let : Algebra A Γ(Spec B, ⊤) := ((Scheme.ΓSpecIso B).inv.hom.comp f.hom).toAlgebra
  have : IsScalarTower A B Γ(Spec B, ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A Γ(Spec A, ⊤) Γ(Spec B, ⊤) := .of_algebraMap_eq fun r ↦
    congr($(Scheme.ΓSpecIso_inv_naturality f) r)
  have : IsIso (CommRingCat.ofHom (algebraMap A Γ(Spec A, ⊤))) :=
    inferInstanceAs (IsIso (Scheme.ΓSpecIso A).inv)
  have : IsIso (CommRingCat.ofHom (algebraMap B Γ(Spec B, ⊤))) :=
    inferInstanceAs (IsIso (Scheme.ΓSpecIso B).inv)
  have : Algebra.IsPushout A Γ(Spec A, ⊤) B Γ(Spec B, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (.of_horiz_isIso ⟨(Scheme.ΓSpecIso_inv_naturality f).symm⟩)
  exact hφ.restrictScalars_of_isPushout

/-- For a quasi-coherent sheaf `E` on `Y`, the restriction map `Γ(Spec A, x^* E) ⟶ Γ(Spec B, y^* E)`
is a base change for the rings of global functions of `Spec A` and `Spec B`. -/
private theorem exists_isBaseChange_bigSectionsRestrictLE (E : Y.Modules) [E.IsQuasicoherent]
    {A B : CommRingCat.{u}} (f : A ⟶ B) {x : Spec A ⟶ Y} {y : Spec B ⟶ Y}
    (h : Spec.map f ≫ x = y) :
    letI : Algebra Γ(Spec A, ⊤) Γ(Spec B, ⊤) := (Spec.map f).appTop.hom.toAlgebra
    letI := Module.compHom Γ((Scheme.Modules.pullback y).obj E, ⊤) (Spec.map f).appTop.hom
    haveI : IsScalarTower Γ(Spec A, ⊤) Γ(Spec B, ⊤) Γ((Scheme.Modules.pullback y).obj E, ⊤) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    ∃ φ : Γ((Scheme.Modules.pullback x).obj E, ⊤) →ₗ[Γ(Spec A, ⊤)]
        Γ((Scheme.Modules.pullback y).obj E, ⊤),
      (∀ s, φ s = E.bigSectionsRestrictLE (Spec.map f) h ⊤ ⊤ (by simp) s) ∧
        IsBaseChange Γ(Spec B, ⊤) φ := by
  let M := (Scheme.Modules.pullback x).obj E
  let N := (Scheme.Modules.pullback y).obj E
  let : Algebra Γ(Spec A, ⊤) Γ(Spec B, ⊤) := (Spec.map f).appTop.hom.toAlgebra
  let := Module.compHom Γ(N, ⊤) (Spec.map f).appTop.hom
  have : IsScalarTower Γ(Spec A, ⊤) Γ(Spec B, ⊤) Γ(N, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let F : Over.mk y ⟶ Over.mk x := Over.homMk (Spec.map f) h
  let σ : Γ(M, ⊤) →ₛₗ[(Spec.map f).appTop.hom] Γ(N, ⊤) := E.bigSectionsRestrict F
  let φ : Γ(M, ⊤) →ₗ[Γ(Spec A, ⊤)] Γ(N, ⊤) := σ.toLinearMapOfCompHom fun _ _ ↦ rfl
  have hφ (s) : φ s = E.bigSectionsRestrictLE (Spec.map f) h ⊤ ⊤ (by simp) s :=
    congr($(σ.coe_toLinearMapOfCompHom _) s).trans
      (E.bigSectionsRestrict_eq_bigSectionsRestrictLE F s)
  have hbc : IsBaseChange Γ(Spec B, ⊤) φ :=
    (Spec.map f).isBaseChange_app_pullbackSectionsLE_of_isIso M
      ((Scheme.Modules.pullbackComp (Spec.map f) x).hom.app E ≫
        (Scheme.Modules.pullbackCongr h).hom.app E) (isAffineOpen_top _) (isAffineOpen_top _) le_top
      (fun r ↦ congr($(Scheme.Hom.appLE_eq_app _) r).symm) φ fun s ↦
        (hφ s).trans (E.bigSectionsRestrictLE_apply _ h ⊤ ⊤ _ s)
  exact ⟨φ, hφ, hbc⟩

/-- **The module of points of a quasi-coherent sheaf is Cartesian**: along a map of perfect rings
`A ⟶ B`, the sections of the pullback of a quasi-coherent sheaf on `Y` to `Spec A` base change to
those of its pullback to `Spec B`. -/
theorem isCartesian_pointModuleFunctor (E : Y.Modules) [E.IsQuasicoherent] :
    ((pointModuleFunctor p Y).obj E).IsCartesian := by
  refine PointModule.isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let P := (pointModuleFunctor p Y).obj E
  let M := (Scheme.Modules.pullback x).obj E
  let N := (Scheme.Modules.pullback y).obj E
  let : Algebra Γ(Spec A.obj, ⊤) Γ(Spec B.obj, ⊤) := (Spec.map f.hom).appTop.hom.toAlgebra
  let := Module.compHom Γ(N, ⊤) (Spec.map f.hom).appTop.hom
  have : IsScalarTower Γ(Spec A.obj, ⊤) Γ(Spec B.obj, ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨φ₀, hφ, hbc⟩ := exists_isBaseChange_bigSectionsRestrictLE E f.hom h
  let φ : Γ(M, ⊤) →ₗ[Γ(Spec A.obj, ⊤)] Γ(N, ⊤) := φ₀
  -- The rings of global functions are identified with `A` and `B`.
  let : Algebra A.obj B.obj := f.hom.hom.toAlgebra
  let : Algebra A.obj Γ(Spec A.obj, ⊤) := (Scheme.ΓSpecIso A.obj).inv.hom.toAlgebra
  let : Algebra B.obj Γ(Spec B.obj, ⊤) := (Scheme.ΓSpecIso B.obj).inv.hom.toAlgebra
  let := Module.compHom Γ(M, ⊤) (Scheme.ΓSpecIso A.obj).inv.hom
  let := Module.compHom Γ(N, ⊤) (Scheme.ΓSpecIso B.obj).inv.hom
  let := Module.compHom Γ(N, ⊤) ((Scheme.ΓSpecIso B.obj).inv.hom.comp f.hom.hom)
  have : IsScalarTower A.obj Γ(Spec A.obj, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower B.obj Γ(Spec B.obj, ⊤) Γ(N, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A.obj B.obj Γ(N, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A.obj Γ(Spec A.obj, ⊤) Γ(N, ⊤) := .of_algebraMap_smul fun r n ↦
    congr($((Scheme.ΓSpecIso_inv_naturality f.hom).symm) r • n)
  have hbc' := isBaseChange_restrictScalars_ΓSpecIso f.hom (φ := φ) hbc
  let := Module.compHom (P.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (P.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  let l : P.value x →ₗ[A.obj] P.value y := (P.restrict f h).hom
  refine (P.isIso_homEquiv_symm_restrict_iff f h rfl (l := l) fun _ ↦ rfl).mpr ?_
  let eM : Γ(M, ⊤) ≃ₗ[A.obj] P.value x :=
    (E.pointModuleValue x).toLinearEquiv fun r a ↦ (E.smul_pointModuleValue x r a).symm
  let eN : Γ(N, ⊤) ≃ₗ[B.obj] P.value y :=
    (E.pointModuleValue y).toLinearEquiv fun r a ↦ (E.smul_pointModuleValue y r a).symm
  have hl : l ∘ₗ eM.toLinearMap =
      (eN.restrictScalars A.obj).toLinearMap ∘ₗ φ.restrictScalars A.obj :=
    LinearMap.ext fun s ↦ (E.restrict_pointModuleValue f h s).trans
      (congrArg (E.pointModuleValue y) (hφ s).symm)
  exact (IsBaseChange.iff_of_equiv_comm eM eN hl).mp hbc'

/-- The value at `x` of the module of points of `E` as the `A`-module of global sections of the
sheaf `x^* E` on `Spec A`. -/
private noncomputable def valueEquiv (E : Y.Modules) (x : Spec A.obj ⟶ Y) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback x).obj E) ≃ₗ[A.obj]
      ((pointModuleFunctor p Y).obj E).value x :=
  let N := (Scheme.Modules.pullback x).obj E
  (N.moduleSpecΓAddEquiv.trans (E.pointModuleValue x)).toLinearEquiv fun r a ↦
    (congrArg (E.pointModuleValue x) (N.moduleSpecΓAddEquiv_smul r a)).trans
      (E.smul_pointModuleValue x r _).symm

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
