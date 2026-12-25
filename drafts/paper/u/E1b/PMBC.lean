/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

/-!
# Values of Cartesian modules as tensor products

Let `M` be a Cartesian module on a functor `F` of perfect rings, let `f : A ⟶ B` be a map of perfect
rings and let `y ∈ F(B)` be the image of `x ∈ F(A)`. This file gives the isomorphism
`B ⊗[A] M_x ≅ M_y` as an equivalence of `B`-modules, and shows that it is natural in `B`.

## Main declarations

* `TauCeti.PointModule.IsCartesian.baseChangeEquiv`: the isomorphism `B ⊗[A] M_x ≃ₗ[B] M_y`,
  `b ⊗ a ↦ b • restrict a`.
* `TauCeti.PointModule.IsCartesian.restrict_baseChangeEquiv`: for a map `g : B ⟶ C`, the transition
  map `M_y → M_z` corresponds to `g ⊗ id`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes).
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PointModule.IsCartesian

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B C : PerfAlg.{u} p}

/-- For a Cartesian module `M`, a map `f : A ⟶ B` and `y = F(f) x`, the value `M_y` is the scalar
extension to `B` of the `A`-module `M_x`. See
`TauCeti.PointModule.IsCartesian.baseChangeEquiv_tmul` for the values on pure tensors. -/
noncomputable def baseChangeEquiv (hM : M.IsCartesian) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) [Algebra A.obj B.obj] (hf : algebraMap A.obj B.obj = f.hom.hom) :
    B.obj ⊗[A.obj] M.value x ≃ₗ[B.obj] M.value y :=
  letI := Module.compHom (M.value y) f.hom.hom
  haveI : IsScalarTower A.obj B.obj (M.value y) :=
    .of_algebraMap_smul fun r a ↦ congr($hf r • a)
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  (hM.isBaseChange f h hf (l := l) fun _ ↦ rfl).equiv

/-- The isomorphism `B ⊗[A] M_x ≅ M_y` is given by `b ⊗ a ↦ b • restrict a`. Here `restrict a` is
read as an element of the `B`-module `M_y`. -/
@[simp]
theorem baseChangeEquiv_tmul (hM : M.IsCartesian) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) [Algebra A.obj B.obj] (hf : algebraMap A.obj B.obj = f.hom.hom)
    (b : B.obj) (a : M.value x) :
    hM.baseChangeEquiv f h hf (b ⊗ₜ a) = b • (show M.value y from M.restrict f h a) := by
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) :=
    .of_algebraMap_smul fun r a ↦ congr($hf r • a)
  exact IsBaseChange.equiv_tmul _ b a

/-- The isomorphisms `B ⊗[A] M_x ≅ M_y` are compatible with the transition maps along a map
`g : B ⟶ C` of perfect rings over `A`, which is given a second time as the algebra map `g'`. -/
theorem restrict_baseChangeEquiv (hM : M.IsCartesian) {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C}
    (hfg : f ≫ g = f') {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y)
    (h' : F.map g y = z) (h'' : F.map f' x = z) [Algebra A.obj B.obj] [Algebra A.obj C.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) (hf' : algebraMap A.obj C.obj = f'.hom.hom)
    {g' : B.obj →ₐ[A.obj] C.obj} (hg : ∀ b, g' b = g.hom.hom b) (t : B.obj ⊗[A.obj] M.value x) :
    M.restrict g h' (hM.baseChangeEquiv f h hf t) =
      hM.baseChangeEquiv f' h'' hf' (g'.toLinearMap.rTensor (M.value x) t) := by
  subst hfg
  induction t using TensorProduct.inductionOn with
  | tmul b a =>
    rw [LinearMap.rTensor_tmul, baseChangeEquiv_tmul, baseChangeEquiv_tmul]
    refine (M.restrict_smul g h' b _).trans ?_
    rw [M.restrict_restrict f g h h' a, ← hg]
    rfl
  | add t u ht hu =>
    refine (congrArg _ (map_add _ t u)).trans ((map_add (M.restrict g h').hom _ _).trans
      ((congrArg₂ (· + ·) ht hu).trans ?_))
    exact ((congrArg _ (map_add _ t u)).trans (map_add _ _ _)).symm

end TauCeti.PointModule.IsCartesian
