/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Monoidal.TensorPow.LaxMonoidalFunctor

import TauCeti.AlgebraicGeometry.Modules.Tensor.PowerSections
import TauCeti.RingTheory.Perfect.PointModule.Elementwise

/-!
# Tensor powers of modules of points

Let `Y` be a scheme and `E` a quasi-coherent `𝒪_Y`-module. The module of points
`x ↦ Γ(Spec A, x^* E^{⊗m})` of the tensor power `E^{⊗m}` is the `m`-th tensor power of the module of
points of `E` (`TauCeti.pointModuleTensorPowIso`). The isomorphism is made from the lax monoidal
structure of `TauCeti.pointModuleFunctor`. It carries the power `a^m` of a section `a` of `x^* E` to
the power `TauCeti.PointModule.pow` of the corresponding element, and the `m`-th power of a global
section of `E`, on a perfect scheme, to the `m`-th power of the section of the module of points. It
is natural in `E`, and compatible with pullback and with `(E^{⊗m})^{⊗k} ≅ E^{⊗(m * k)}`.

So sections of the powers of a line bundle on a perfect scheme can be compared with sections of the
powers of a line bundle on a functor of perfect rings, without an ambiguity by units.

## Main declarations

* `TauCeti.pointModuleTensorPowIso p E m`: the isomorphism.
* `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleTensorPowIso_hom`,
  `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleTensorPowIso_hom_eval`: its values on powers of
  elements and of global sections.
* `TauCeti.pointModuleTensorPowIso_hom_naturality`, `TauCeti.pointModuleTensorPowIso_pullback`,
  `TauCeti.pointModuleTensorPowIso_tensorPowMulIso`: naturality, and the compatibility with pullback
  and with products of exponents.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}}

section Iso

variable (E : Y.Modules) [E.IsQuasicoherent]

private instance isIso_tensorPowComparison_pointModuleFunctor (m : ℕ) :
    IsIso ((pointModuleFunctor p Y).tensorPowComparison E m) :=
  (pointModuleFunctor p Y).isIso_tensorPowComparison E m

/-- **Tensor powers.** For quasi-coherent `E`, the module of points of `E^{⊗m}` is the `m`-th tensor
power of the module of points of `E`. The inverse is the comparison map of the lax monoidal functor
`TauCeti.pointModuleFunctor`. -/
noncomputable def pointModuleTensorPowIso (p : ℕ) (E : Y.Modules) [E.IsQuasicoherent] (m : ℕ) :
    (pointModuleFunctor p Y).obj (tensorPow E m) ≅
      tensorPow ((pointModuleFunctor p Y).obj E) m :=
  (asIso ((pointModuleFunctor p Y).tensorPowComparison E m)).symm

/-- The inverse of `TauCeti.pointModuleTensorPowIso` is the comparison map for tensor powers of the
lax monoidal functor `TauCeti.pointModuleFunctor`. -/
theorem pointModuleTensorPowIso_inv (m : ℕ) :
    (pointModuleTensorPowIso p E m).inv = (pointModuleFunctor p Y).tensorPowComparison E m :=
  (rfl)

variable {E} in
/-- The isomorphism `TauCeti.pointModuleTensorPowIso` is natural in the module. -/
@[reassoc]
theorem pointModuleTensorPowIso_hom_naturality {G : Y.Modules} [G.IsQuasicoherent] (φ : E ⟶ G)
    (m : ℕ) :
    (pointModuleFunctor p Y).map (tensorPowMap φ m) ≫ (pointModuleTensorPowIso p G m).hom =
      (pointModuleTensorPowIso p E m).hom ≫
        tensorPowMap ((pointModuleFunctor p Y).map φ) m := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, pointModuleTensorPowIso_inv,
    pointModuleTensorPowIso_inv, Functor.tensorPowComparison_naturality]

/-- **Products of exponents.** The isomorphisms `TauCeti.pointModuleTensorPowIso` are compatible
with the identifications `(E^{⊗m})^{⊗k} ≅ E^{⊗(m * k)}`. -/
@[reassoc]
theorem pointModuleTensorPowIso_tensorPowMulIso (m k : ℕ) :
    (pointModuleFunctor p Y).map (tensorPowMulIso E m k).hom ≫
        (pointModuleTensorPowIso p E (m * k)).hom =
      (pointModuleTensorPowIso p (tensorPow E m) k).hom ≫
        tensorPowMap (pointModuleTensorPowIso p E m).hom k ≫
          (tensorPowMulIso ((pointModuleFunctor p Y).obj E) m k).hom := by
  have h := (pointModuleFunctor p Y).tensorPowMulIso_hom_comp_tensorPowComparison E m k
  rw [← pointModuleTensorPowIso_inv, ← pointModuleTensorPowIso_inv,
    ← pointModuleTensorPowIso_inv, ← tensorPowMapIso_inv] at h
  rw [← tensorPowMapIso_hom, ← cancel_epi ((tensorPowMapIso (pointModuleTensorPowIso p E m) k).inv ≫
    (pointModuleTensorPowIso p (tensorPow E m) k).inv), Category.assoc, Category.assoc,
    ← reassoc_of% h]
  simp only [Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- **Pullback.** For `g : Y' ⟶ Y`, the isomorphisms `TauCeti.pointModuleTensorPowIso` for `E` and
`g^* E` are compatible with the identifications of the module of points of `g^* E^{⊗m}` with the
pullback of the module of points of `E^{⊗m}`. -/
@[reassoc]
theorem pointModuleTensorPowIso_pullback {Y' : Scheme.{u}} (g : Y' ⟶ Y) (m : ℕ) :
    (PointModule.pullback (perfectPointsMap p g)).map (pointModuleTensorPowIso p E m).hom ≫
        (PointModule.pullbackTensorPowIso (perfectPointsMap p g) _ m).hom ≫
          tensorPowMap ((pointModuleFunctorPullbackIso p g).hom.app E) m =
      (pointModuleFunctorPullbackIso p g).hom.app (tensorPow E m) ≫
        (pointModuleFunctor p Y').map ((Scheme.Modules.pullback g).mapTensorPowIso E m).hom ≫
          (pointModuleTensorPowIso p ((Scheme.Modules.pullback g).obj E) m).hom := by
  have h := NatTrans.tensorPowComparison_comp_app (pointModuleFunctorPullbackIso p g).hom E m
  rw [Functor.tensorPowComparison_comp, Functor.tensorPowComparison_comp,
    ← Functor.mapTensorPowIso_inv_eq_tensorPowComparison,
    ← Functor.mapTensorPowIso_inv_eq_tensorPowComparison, ← pointModuleTensorPowIso_inv,
    ← pointModuleTensorPowIso_inv, Category.assoc] at h
  rw [← cancel_epi (((PointModule.pullback (perfectPointsMap p g)).mapTensorPowIso _ m).inv ≫
    (PointModule.pullback (perfectPointsMap p g)).map (pointModuleTensorPowIso p E m).inv),
    Category.assoc, Category.assoc, reassoc_of% h]
  simp [← Functor.map_comp_assoc]

end Iso

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

variable {p : ℕ} {Y : Scheme.{u}} (E : Y.Modules) (m : ℕ) {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y)

/-- The comparison map for tensor powers of the module of points functor carries the power of an
element `a` of `Γ(Spec A, x^* E)` to the power of `a` as a section of `x^* E`. -/
private theorem appAt_tensorPowComparison_pow (a : Γ((pullback x).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctor p Y).tensorPowComparison E m) x
        (PointModule.pow (F := perfectPoints p Y) (E.pointModuleValue x a) m) =
      (tensorPow E m).pointModuleValue x
        (((pullback x).mapTensorPowIso E m).inv.app ⊤ (tensorPowSection a m)) := by
  induction m with
  | zero =>
    rw [Functor.tensorPowComparison_zero, Functor.mapTensorPowIso_zero, Iso.symm_inv,
      Functor.Monoidal.εIso_hom, pullback_ε]
    refine (congrArg _ (PointModule.pow_zero (F := perfectPoints p Y)
      (E.pointModuleValue x a))).trans ((appAt_pointModuleFunctor_ε x 1).trans
        (congrArg _ (congrArg _ ?_)))
    exact (map_one (Scheme.ΓSpecIso A.obj).inv.hom).trans (tensorPowSection_zero a).symm
  | succ m ih =>
    rw [Functor.tensorPowComparison_succ, Functor.mapTensorPowIso_succ_inv, tensorPowSection_succ]
    let M := (pointModuleFunctor p Y).obj E
    let b := ((pullback x).mapTensorPowIso E m).inv.app ⊤ (tensorPowSection a m)
    have h : PointModule.appAt (M ◁ (pointModuleFunctor p Y).tensorPowComparison E m) x
        (PointModule.pow (F := perfectPoints p Y) (E.pointModuleValue x a) (m + 1)) =
          (E.pointModuleValue x a ⊗ₜ[A.obj] (tensorPow E m).pointModuleValue x b :
            M.value x ⊗[A.obj] ((pointModuleFunctor p Y).obj (tensorPow E m)).value x) :=
      (congrArg _ (PointModule.pow_succ (F := perfectPoints p Y) _ m)).trans
        ((PointModule.appAt_whiskerLeft_tmul M _ x _ _).trans (congrArg _ ih))
    refine (PointModule.appAt_comp _ _ _ _).trans ((congrArg _ h).trans ?_)
    refine (E.appAt_pointModuleFunctor_μ_tmul (tensorPow E m) x a b).trans (congrArg _ ?_)
    rw [Hom.comp_app, ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight]

variable [E.IsQuasicoherent]

/-- The isomorphism `TauCeti.pointModuleTensorPowIso` carries the `m`-th power of an element `a` of
`Γ(Spec A, x^* E)`, as a section of `x^* E^{⊗m} ≅ (x^* E)^{⊗m}`, to the `m`-th power of the
corresponding element of the module of points. -/
@[simp]
theorem appAt_pointModuleTensorPowIso_hom (a : Γ((pullback x).obj E, ⊤)) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        ((tensorPow E m).pointModuleValue x
          (((pullback x).mapTensorPowIso E m).inv.app ⊤ (tensorPowSection a m))) =
      PointModule.pow (E.pointModuleValue x a) m :=
  (congrArg _ (E.appAt_tensorPowComparison_pow m x a).symm).trans
    congr(PointModule.appAt $((pointModuleTensorPowIso p E m).inv_hom_id) x
      (PointModule.pow (E.pointModuleValue x a) m))

/-- On a perfect scheme `Y`, the isomorphism `TauCeti.pointModuleTensorPowIso` carries powers of
sections to powers of sections: the value at `x` of the section given by the `m`-th power of
`s ∈ Γ(Y, E)` is carried to the `m`-th power of the value at `x` of the section given by `s`. -/
theorem appAt_pointModuleTensorPowIso_hom_eval [Fact p.Prime] [Y.IsPerfect p] (s : Γ(E, ⊤)) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        (PointModule.eval (((tensorPow E m).pointModuleSectionsEquiv (p := p)).symm
          (tensorPowSection s m)) x) =
      PointModule.pow (PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) x) m := by
  -- The pullback `x^* (s^m)` is the power `(x^* s)^m`, read in `x^* E^{⊗m} ≅ (x^* E)^{⊗m}`.
  have h := ((pullback x).mapTensorPowIso E m).modules_hom_inv_id_app_apply ⊤
    (x.pullbackSectionsLE _ ⊤ ⊤ le_top (tensorPowSection s m))
  rw [x.mapTensorPowIso_hom_app_pullbackSectionsLE E ⊤ le_top s m, x.pullbackSectionsLE_top,
    x.pullbackSectionsLE_top] at h
  refine (congrArg _ ((eval_pointModuleSectionsEquiv_symm _ _ x).trans (congrArg _ h.symm))).trans
    ((E.appAt_pointModuleTensorPowIso_hom m x _).trans ?_)
  exact congrArg (PointModule.pow (F := perfectPoints p Y) · m)
    (E.eval_pointModuleSectionsEquiv_symm s x).symm

end AlgebraicGeometry.Scheme.Modules
