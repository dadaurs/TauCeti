/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.RingTheory.Grassmannian
public import TauCeti.RingTheory.Perfect.PointModule.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Quotients of modules on functors of perfect rings

Let `φ : M ⟶ Q` be a morphism of modules on a functor `F` of perfect rings
(`TauCeti.PointModule F`) which is surjective on values, so that `Q` is the quotient of `M` by the
kernels `N_x` of `M_x → Q_x`. This file gives conditions for `Q` to be Cartesian or a vector bundle.
If `M` is Cartesian, and `N_y` is spanned by the image of `N_x` for every transition map
`M_x → M_y`, then `Q` is Cartesian. If moreover every `N_x` is a point of the Grassmannian of
quotients of rank `r` of `M_x`, that is, `Q_x` is finite projective of rank `r`, then `Q` is a
vector bundle of rank `r`.

## Main definitions

* `TauCeti.PointModule.mkSubmodule`: the submodule of `M` with given values. Its quotient is
  `PresheafOfModules.Submodule.quotient`.

## Main results

* `TauCeti.PointModule.IsCartesian.of_surjective`: Cartesian quotients.
* `TauCeti.PointModule.IsCartesian.isVectorBundle_of_surjective`: quotients which are vector
  bundles.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M Q : PointModule F}

/-! ### Submodules -/

/-- The submodule of `M` with given values at the points, submodules `N_x ⊆ M_x` which are stable
under the transition maps. -/
def mkSubmodule (N : ∀ (A : PerfAlg.{u} p) (x : F.obj A), Submodule A.obj (M.value x))
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
      ∀ a ∈ N A x, M.restrict f h a ∈ N B y) : M.Submodule where
  obj X := N X.unop.unop.obj X.unop.unop.val
  map f a ha := by
    have := h _ _ f.unop.unop.hom _ _ f.unop.unop.map_val a ha
    rw [restrict_eq_map] at this
    exact this

/-- The values of the submodule with given values. -/
@[simp]
theorem mkSubmodule_obj (N : ∀ (A : PerfAlg.{u} p) (x : F.obj A), Submodule A.obj (M.value x))
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
      ∀ a ∈ N A x, M.restrict f h a ∈ N B y) {A : PerfAlg.{u} p} (x : F.obj A) :
    (mkSubmodule N h).obj (op (op (F.elementsMk A x))) = N A x :=
  (rfl)

/-! ### Quotients -/

namespace IsCartesian

/-- **Quotients of Cartesian modules.** Let `φ : M ⟶ Q` be surjective on values, with `M` Cartesian.
If the kernel at `y` is spanned by the image of the kernel at `x` for every transition map
`M_x → M_y`, then `Q` is Cartesian. -/
theorem of_surjective (hM : M.IsCartesian) (φ : M ⟶ Q)
    (hφ : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Function.Surjective (appAt φ x))
    (hker : ∀ ⦃A B : PerfAlg.{u} p⦄ (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
      LinearMap.ker (appAt φ y).hom ≤
        Submodule.span B.obj (M.restrict f h '' LinearMap.ker (appAt φ x).hom)) :
    Q.IsCartesian := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (Q.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  have : IsScalarTower A.obj B.obj (Q.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  let l' : Q.value x →ₗ[A.obj] Q.value y := (Q.restrict f h).hom
  refine (Q.isIso_homEquiv_symm_restrict_iff f h rfl (l := l') fun _ ↦ rfl).mpr ?_
  -- `M_y` is the base change of `M_x`, and the kernel at `y` is the image of the base change of
  -- the kernel at `x`.
  let i := l ∘ₗ (LinearMap.ker (appAt φ x).hom).subtype
  refine IsBaseChange.of_right_exact B.obj (TensorProduct.mk A.obj B.obj _ 1) l l'
    (f := (LinearMap.ker (appAt φ x).hom).subtype) (g := (appAt φ x).hom)
    (f' := i.liftBaseChange B.obj) (g' := (appAt φ y).hom) ?_
    (LinearMap.ext fun a ↦ (appAt_restrict φ f h a).symm)
    (TensorProduct.isBaseChange ..) (hM.isBaseChange f h rfl fun _ ↦ rfl)
    (LinearMap.exact_subtype_ker_map _) (hφ x) ?_ (hφ y)
  · ext a
    simp [i]
  · rw [LinearMap.exact_iff, LinearMap.range_liftBaseChange]
    refine le_antisymm ((hker f x y h).trans (Submodule.span_mono ?_)) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact (appAt_restrict φ f h a).trans
        ((congrArg (Q.restrict f h) a.property).trans (map_zero (Q.restrict f h).hom))

/-- **Quotients which are vector bundles.** Let `φ : M ⟶ Q` be surjective on values, with `M`
Cartesian. If the kernel at `y` is spanned by the image of the kernel at `x` for every transition
map `M_x → M_y`, and the kernel at each `x` is a point of the Grassmannian of quotients of rank `r`
of `M_x`, then `Q` is a vector bundle of rank `r`. -/
theorem isVectorBundle_of_surjective (hM : M.IsCartesian) (φ : M ⟶ Q)
    (hφ : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Function.Surjective (appAt φ x))
    (hker : ∀ ⦃A B : PerfAlg.{u} p⦄ (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
      LinearMap.ker (appAt φ y).hom ≤
        Submodule.span B.obj (M.restrict f h '' LinearMap.ker (appAt φ x).hom)) {r : ℕ}
    (N : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Module.Grassmannian A.obj (M.value x) r)
    (hN : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), LinearMap.ker (appAt φ x).hom = (N x).toSubmodule) :
    Q.IsVectorBundle r := by
  have e {A : PerfAlg.{u} p} (x : F.obj A) :
      (M.value x ⧸ (N x).toSubmodule) ≃ₗ[A.obj] Q.value x :=
    Submodule.quotEquivOfEq _ _ (hN x).symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ (hφ x)
  exact ⟨hM.of_surjective φ hφ hker, fun x ↦ .equiv (e x), fun x ↦ .of_equiv (e x),
    fun x q ↦ by rw [← Module.rankAtStalk_eq_of_equiv (e x), (N x).rankAtStalk_eq]⟩

end IsCartesian

end TauCeti.PointModule
