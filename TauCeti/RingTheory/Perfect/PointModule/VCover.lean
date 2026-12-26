/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Category.Ring.Pushout.Perfect
import TauCeti.RingTheory.Flat.Reduced.PerfectField
import TauCeti.RingTheory.Perfect.PointModule.BaseChange
import TauCeti.RingTheory.RingHom.VCover.FiniteFamily

/-!
# Modules on functors of perfect rings: perfect fields and v-covers

Let `M` be a Cartesian module on a functor `F` of perfect rings, for instance a vector bundle, and
let `x ∈ F(A)` be a point at which the value `M_x` is a flat `A`-module. This file has two ways to
determine and to construct elements of `M_x`.

* Two elements of `M_x` are equal if they agree at all maps from `A` to perfect fields. This holds
  because perfect rings are reduced.
* A family of elements over the members of a finite family `A ⟶ B k` which is jointly a v-cover
  comes from a unique element of `M_x`, if its members agree over every perfect ring that receives
  two of them. So the elements of vector bundles satisfy v-descent.

The two are used together: the compatibility over all perfect rings can be checked at perfect
fields. In this way sections of line bundles on the Witt vector affine Schubert varieties are glued
from sections over resolutions.

## Main results

* `TauCeti.PointModule.IsCartesian.eq_of_forall_isField`: perfect fields detect elements.
* `TauCeti.PointModule.IsCartesian.existsUnique_restrict_eq`: descent of elements along finite
  v-covering families.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B C : PerfAlg.{u} p}

/-- The isomorphisms `B ⊗[A] M_x ≅ M_y` commute with the transition maps, also if the factors of the
tensor products are exchanged. -/
private theorem IsCartesian.baseChangeEquiv_comm_lTensor (hM : M.IsCartesian) {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ C} (hfg : f ≫ g = f') {x : F.obj A} {y : F.obj B} {z : F.obj C}
    (h : F.map f x = y) (h' : F.map g y = z) (h'' : F.map f' x = z) [Algebra A.obj B.obj]
    [Algebra A.obj C.obj] (hf : algebraMap A.obj B.obj = f.hom.hom)
    (hf' : algebraMap A.obj C.obj = f'.hom.hom) {g' : B.obj →ₐ[A.obj] C.obj}
    (hg : ∀ b, g' b = g.hom.hom b) (t : M.value x ⊗[A.obj] B.obj) :
    hM.baseChangeEquiv f' h'' hf' (TensorProduct.comm _ _ _ (g'.toLinearMap.lTensor _ t)) =
      M.restrict g h' (hM.baseChangeEquiv f h hf (TensorProduct.comm _ _ _ t)) := by
  rw [← LinearMap.rTensor_comm, hM.restrict_baseChangeEquiv hfg h h' h'' hf hf' hg]

variable [Fact p.Prime]

/-- **Perfect fields detect elements of Cartesian modules.** Let `M` be a Cartesian module on `F`,
for instance a vector bundle, whose value at `x ∈ F(A)` is flat. Two elements of `M_x` are equal if
they have the same image in `M_{F(φ) x}` for every map `φ : A ⟶ K` to a perfect field. -/
theorem IsCartesian.eq_of_forall_isField (hM : M.IsCartesian) {x : F.obj A}
    [Module.Flat A.obj (M.value x)] {s t : M.value x}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      M.restrict φ (rfl : F.map φ x = _) s = M.restrict φ rfl t) : s = t := by
  refine Module.Flat.eq_of_forall_perfectField_one_tmul_eq p A.natCast_eq_zero fun K _ _ _ _ ↦ ?_
  let f : A ⟶ .ofField p K := ObjectProperty.homMk (CommRingCat.ofHom (algebraMap A.obj K))
  refine (hM.baseChangeEquiv f (rfl : F.map f x = _) rfl).injective ?_
  rw [IsCartesian.baseChangeEquiv_tmul, IsCartesian.baseChangeEquiv_tmul]
  exact congrArg (_ • ·) (h _ (Field.toIsField K) f)

/-- **Descent of elements along finite v-covering families.** Let `M` be a Cartesian module on `F`,
for instance a vector bundle, whose value at `x ∈ F(A)` is flat, and let `f k : A ⟶ B k` be a finite
family which is jointly a v-cover. A family of elements `s k` of the values at the points
`F(f k) x`, such that `s k` and `s l` have the same image over every perfect ring `C` that receives
`B k` and `B l` over `A`, comes from a unique element of `M_x`. -/
theorem IsCartesian.existsUnique_restrict_eq (hM : M.IsCartesian) (x : F.obj A)
    [Module.Flat A.obj (M.value x)] {κ : Type} [Finite κ] {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (s : ∀ k, M.value (F.map (f k) x))
    (hs : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C) (h : f k ≫ g₁ = f l ≫ g₂),
      M.restrict (y := F.map (f k ≫ g₁) x) g₁ (by simp) (s k) =
        M.restrict (y := F.map (f k ≫ g₁) x) g₂ (by rw [h]; simp) (s l)) :
    ∃! t : M.value x, ∀ k, M.restrict (f k) rfl t = s k := by
  let (k : κ) : Algebra A.obj (B k).obj := (f k).hom.hom.toAlgebra
  let e (k : κ) : M.value x ⊗[A.obj] (B k).obj ≃+ M.value (F.map (f k) x) :=
    (TensorProduct.comm A.obj _ _).toAddEquiv.trans (hM.baseChangeEquiv (f k) rfl rfl).toAddEquiv
  refine (existsUnique_congr fun t ↦ forall_congr' fun k ↦ ?_).mp
    (hf.existsUnique_forall_tmul_one_eq p (P := M.value x) (fun k ↦ (e k).symm (s k)) fun k l ↦ ?_)
  · rw [AddEquiv.eq_symm_apply]
    exact iff_of_eq (congrArg (· = s k)
      ((hM.baseChangeEquiv_tmul (f k) rfl rfl 1 t).trans (one_smul _ _)))
  -- The isomorphisms carry the maps from `B k` and `B l` to `B k ⊗[A] B l` to transition maps.
  have hkl := (PerfAlg.isPushout_tensorObj (A := A) (f := f k) (g := f l) rfl rfl).w
  let q := f k ≫ PerfAlg.tensorInl A (B k) (B l)
  refine (TensorProduct.comm _ _ _).injective ((hM.baseChangeEquiv q rfl rfl).injective ?_)
  refine (hM.baseChangeEquiv_comm_lTensor (g := PerfAlg.tensorInl A (B k) (B l)) rfl rfl (by simp)
    rfl rfl rfl (fun _ ↦ rfl) _).trans (Eq.trans ?_ (hM.baseChangeEquiv_comm_lTensor
      (g := PerfAlg.tensorInr A (B k) (B l)) hkl.symm rfl (by simp [hkl]) rfl rfl rfl
        (fun _ ↦ rfl) _).symm)
  exact (congrArg _ ((e k).apply_symm_apply _)).trans
    ((hs k l _ _ _ hkl).trans (congrArg _ ((e l).apply_symm_apply _)).symm)

end TauCeti.PointModule
