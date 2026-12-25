/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.RingTheory.Flat.Reduced.PrimeDetection
import TauCeti.RingTheory.Perfect.PerfectClosure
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

/-- For a Cartesian module, `a ⊗ b ↦ b • restrict a` is an isomorphism `M_x ⊗[A] B ≅ M_y`. Here
`restrict a` is read as an element of the `B`-module `M_y`. -/
private theorem IsCartesian.exists_addEquiv (hM : M.IsCartesian) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) :
    ∃ e : M.value x ⊗[A.obj] B.obj ≃+ M.value y, ∀ (a : M.value x) (b : B.obj),
      e (a ⊗ₜ b) = b • (show M.value y from M.restrict f h a) := by
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) :=
    .of_algebraMap_smul fun r a ↦ congr($hf r • a)
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  have hl : IsBaseChange B.obj l := hM.isBaseChange f h hf fun _ ↦ rfl
  exact ⟨(TensorProduct.comm A.obj (M.value x) B.obj).toAddEquiv.trans hl.equiv.toAddEquiv,
    fun a b ↦ hl.equiv_tmul b a⟩

/-- The isomorphisms `M_x ⊗[A] B ≅ M_y` of `TauCeti.PointModule.IsCartesian.exists_addEquiv` are
compatible with the transition maps along `g : B ⟶ C`. -/
private theorem restrict_apply_eq_apply_lTensor {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C}
    (hfg : f ≫ g = f') {x : F.obj A} {y : F.obj B} {z : F.obj C} {h : F.map f x = y}
    (h' : F.map g y = z) {h'' : F.map f' x = z} [Algebra A.obj B.obj] [Algebra A.obj C.obj]
    {g' : B.obj →ₐ[A.obj] C.obj} (hg : ∀ b, g' b = g.hom.hom b)
    {e : M.value x ⊗[A.obj] B.obj ≃+ M.value y}
    (he : ∀ a b, e (a ⊗ₜ b) = b • (show M.value y from M.restrict f h a))
    {e' : M.value x ⊗[A.obj] C.obj ≃+ M.value z}
    (he' : ∀ a c, e' (a ⊗ₜ c) = c • (show M.value z from M.restrict f' h'' a))
    (t : M.value x ⊗[A.obj] B.obj) :
    M.restrict g h' (e t) = e' (g'.toLinearMap.lTensor (M.value x) t) := by
  subst hfg
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, he, he']
    refine (M.restrict_smul g h' b _).trans ?_
    rw [M.restrict_restrict f g h h' a, ← hg]
    rfl
  | add t u ht hu =>
    refine (congrArg _ (map_add e t u)).trans ((map_add (M.restrict g h').hom _ _).trans
      ((congrArg₂ (· + ·) ht hu).trans ?_))
    exact ((congrArg e' (map_add _ t u)).trans (map_add e' _ _)).symm

variable [Fact p.Prime]

/-- **Perfect fields detect elements of Cartesian modules.** Let `M` be a Cartesian module on `F`,
for instance a vector bundle, whose value at `x ∈ F(A)` is flat. Two elements of `M_x` are equal if
they have the same image in `M_{F(φ) x}` for every map `φ : A ⟶ K` to a perfect field. -/
theorem IsCartesian.eq_of_forall_isField (hM : M.IsCartesian) {x : F.obj A}
    [Module.Flat A.obj (M.value x)] {s t : M.value x}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      M.restrict φ (rfl : F.map φ x = _) s = M.restrict φ rfl t) : s = t := by
  by_contra hst
  obtain ⟨𝔭, _, hx⟩ :=
    Module.Flat.exists_isPrime_notMem_smul_top (A := A.obj) (sub_ne_zero.mpr hst)
  obtain ⟨K, _, _, _, φ, rfl⟩ := 𝔭.exists_ringHom_perfectField_ker_eq A.natCast_eq_zero
  let K' : PerfAlg.{u} p :=
    ⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩
  let f : A ⟶ K' := ObjectProperty.homMk (CommRingCat.ofHom φ)
  let : Algebra A.obj K'.obj := φ.toAlgebra
  suffices h0 : (1 : K'.obj) ⊗ₜ[A.obj] (s - t) = 0 from
    hx (Module.Flat.mem_smul_top_of_one_tmul_mem (S := K'.obj)
      (Ideal.comap_mono ((Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl).le) (h0 ▸ zero_mem _))
  obtain ⟨e, he⟩ := hM.exists_addEquiv f (rfl : F.map f x = _) rfl
  refine (TensorProduct.comm A.obj K'.obj (M.value x)).injective (e.injective ?_)
  rw [TensorProduct.comm_tmul, he, map_zero, map_zero]
  refine (one_smul _ _).trans ((map_sub (M.restrict f rfl).hom s t).trans (sub_eq_zero.mpr ?_))
  exact h K' (Field.toIsField K) f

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
  choose e he using fun k ↦ hM.exists_addEquiv (f k) (rfl : F.map (f k) x = _) rfl
  have h := hf.existsUnique_forall_tmul_one_eq p A.natCast_eq_zero (P := M.value x)
    (fun k ↦ (e k).symm (s k)) ?_
  · refine (existsUnique_congr fun t ↦ forall_congr' fun k ↦ ?_).mp h
    rw [(e k).eq_symm_apply, he]
    exact iff_of_eq (congrArg (· = s k) (one_smul _ _))
  intro k l
  let C : PerfAlg.{u} p := ⟨.of ((B k).obj ⊗[A.obj] (B l).obj),
    A.property.tensorProduct (B k).property (B l).property⟩
  let g₁ : B k ⟶ C := ObjectProperty.homMk (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft : (B k).obj →ₐ[A.obj] _).toRingHom)
  let g₂ : B l ⟶ C := ObjectProperty.homMk (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : (B l).obj →ₐ[A.obj] _).toRingHom)
  have hg : f k ≫ g₁ = f l ≫ g₂ := by
    ext a
    exact ((Algebra.TensorProduct.includeLeft : (B k).obj →ₐ[A.obj] _).commutes a).trans
      ((Algebra.TensorProduct.includeRight : (B l).obj →ₐ[A.obj] (B k).obj ⊗[A.obj] _).commutes
        a).symm
  obtain ⟨e', he'⟩ :=
    hM.exists_addEquiv (f k ≫ g₁) (rfl : F.map (f k ≫ g₁) x = _) (B := C) rfl
  refine e'.injective ?_
  rw [← restrict_apply_eq_apply_lTensor (g := g₁) rfl (by simp) (fun _ ↦ rfl) (he k) he',
    ← restrict_apply_eq_apply_lTensor (g := g₂) hg.symm (by rw [hg]; simp) (fun _ ↦ rfl) (he l) he',
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact hs k l C g₁ g₂ hg

end TauCeti.PointModule
