/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.RingTheory.Grassmannian
public import TauCeti.RingTheory.Perfect.PointModule.Basic
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Quotients of modules on functors of perfect rings

Let `φ : M ⟶ Q` be a morphism of modules on a functor `F` of perfect rings
(`TauCeti.PointModule F`) which is surjective on values, so that `Q` is the quotient of `M` by the
kernels `N_x` of `M_x → Q_x`. If `M` is Cartesian and every `N_x` is a point of the Grassmannian of
quotients of rank `r` of `M_x`, that is, `Q_x` is finite projective of rank `r`, then `Q` is a
vector bundle of rank `r`. Nothing has to be assumed on the transition maps of `Q`: the map
`B ⊗[A] Q_x → Q_y` given by a transition map `Q_x → Q_y` is surjective, since this holds for `M`,
and a surjection between finite projective modules of the same rank is bijective.

## Main definitions

* `TauCeti.PointModule.mkSubmodule`: the submodule of `M` with given values. Its quotient is
  `PresheafOfModules.Submodule.quotient`.

## Main results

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

/-- **Quotients which are vector bundles.** Let `φ : M ⟶ Q` be surjective on values, with `M`
Cartesian. If the kernel at each `x` is a point of the Grassmannian of quotients of rank `r` of
`M_x`, then `Q` is a vector bundle of rank `r`. -/
theorem IsCartesian.isVectorBundle_of_surjective (hM : M.IsCartesian) (φ : M ⟶ Q)
    (hφ : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Function.Surjective (appAt φ x)) {r : ℕ}
    (N : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Module.Grassmannian A.obj (M.value x) r)
    (hN : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), LinearMap.ker (appAt φ x).hom = (N x).toSubmodule) :
    Q.IsVectorBundle r := by
  have e {A : PerfAlg.{u} p} (x : F.obj A) :
      (M.value x ⧸ (N x).toSubmodule) ≃ₗ[A.obj] Q.value x :=
    Submodule.quotEquivOfEq _ _ (hN x).symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ (hφ x)
  have hfin {A : PerfAlg.{u} p} (x : F.obj A) : Module.Finite A.obj (Q.value x) := .equiv (e x)
  have hproj {A : PerfAlg.{u} p} (x : F.obj A) : Module.Projective A.obj (Q.value x) :=
    .of_equiv (e x)
  have hrank {A : PerfAlg.{u} p} (x : F.obj A) (q) :
      Module.rankAtStalk (R := A.obj) (Q.value x) q = r := by
    rw [← Module.rankAtStalk_eq_of_equiv (e x), (N x).rankAtStalk_eq]
  refine ⟨isCartesian_iff.mpr fun A B f x y h ↦ ?_, hfin, hproj, hrank⟩
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (Q.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  have : IsScalarTower A.obj B.obj (Q.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  let l' : Q.value x →ₗ[A.obj] Q.value y := (Q.restrict f h).hom
  refine (Q.isIso_homEquiv_symm_restrict_iff f h rfl (l := l') fun _ ↦ rfl).mpr ?_
  have := hfin x; have := hfin y; have := hproj x; have := hproj y
  -- The image of `Q_x` spans `Q_y`, since the image of `M_x` spans `M_y`; now compare ranks.
  refine .of_span_range_eq_top_of_rankAtStalk_eq ?_ fun m _ ↦ (hrank y _).trans (hrank x _).symm
  have h₁ := (hM.isBaseChange f h rfl (l := l) fun _ ↦ rfl).span_range_eq_top
  have h₂ : LinearMap.range (appAt φ y).hom = ⊤ := LinearMap.range_eq_top.mpr (hφ y)
  rw [eq_top_iff, ← h₂, LinearMap.range_eq_map, ← h₁, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨appAt φ x a, (appAt_restrict φ f h a).symm⟩

end TauCeti.PointModule
