/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The integral divided inverse of linearized Frobenius

For a Kisin module of height at most `h`, write `F` for its linearized Frobenius.
When `E ^ h` is regular, the image bound gives an integral map `V` in the opposite
direction, characterized by `F V = E ^ h`. It also satisfies `V F = E ^ h`.
For minuscule modules this is the map whose transpose gives the twisted dual.

The two image tests below express exactness after reduction modulo `E ^ h`, on representatives.
-/

public section

noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace TauCeti.KisinModule

universe u

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S} {h : ℕ}
  (M : KisinModule σ E) (hE : E ^ h ∈ S⁰) (hM : M.frobenius.HasHeightLE E h)

/-- The unique integral lift of multiplication by `E ^ h` along the linearized Frobenius. -/
def dividedInverse (hE : E ^ h ∈ S⁰) (hM : M.frobenius.HasHeightLE E h) :
    M →ₗ[S] (ModuleCat.extendScalars σ).obj M.toModuleCat :=
  (LinearEquiv.ofInjective M.linearization.hom
    (M.linearization_injective_of_hasHeightLE hE hM)).symm.toLinearMap ∘ₗ
    (E ^ h • LinearMap.id).codRestrict _ (M.hasHeightLE_iff_smul_mem_range_linearization.mp hM)

@[simp]
theorem linearization_dividedInverse (x : M) :
    M.linearization.hom (M.dividedInverse hE hM x) = E ^ h • x := by
  simp [dividedInverse]

@[simp]
theorem dividedInverse_linearization (x : (ModuleCat.extendScalars σ).obj M.toModuleCat) :
    M.dividedInverse hE hM (M.linearization.hom x) = E ^ h • x := by
  apply M.linearization_injective_of_hasHeightLE hE hM
  rw [linearization_dividedInverse, map_smul]

/-- Regularity of the height scalar implies injectivity of the divided inverse. -/
theorem dividedInverse_injective :
    Function.Injective (M.dividedInverse hE hM) := by
  intro x y hxy
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := M) hE
  simpa using congrArg M.linearization.hom hxy

/-- A vector belongs to the image of Frobenius exactly when its divided inverse
is divisible by the height scalar. -/
theorem mem_range_linearization_iff (x : M) :
    x ∈ LinearMap.range M.linearization.hom ↔
      ∃ y, M.dividedInverse hE hM x = E ^ h • y := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, M.dividedInverse_linearization hE hM y⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, M.dividedInverse_injective hE hM
      ((M.dividedInverse_linearization hE hM y).trans hy.symm)⟩

/-- The complementary image test on the Frobenius pullback. -/
theorem mem_range_dividedInverse_iff (y : (ModuleCat.extendScalars σ).obj M.toModuleCat) :
    y ∈ LinearMap.range (M.dividedInverse hE hM) ↔
      ∃ x, M.linearization.hom y = E ^ h • x := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, M.linearization_dividedInverse hE hM x⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, M.linearization_injective_of_hasHeightLE hE hM
      ((M.linearization_dividedInverse hE hM x).trans hx.symm)⟩

/-- Naturality of the divided inverse for a common height bound. -/
theorem dividedInverse_naturality {N : KisinModule σ E} (hN : N.frobenius.HasHeightLE E h)
    (f : M ⟶ N) (x : M) :
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom f.hom)).hom (M.dividedInverse hE hM x) =
      N.dividedInverse hE hN (f.hom x) := by
  have hf : (ModuleCat.extendScalars σ).map (ModuleCat.ofHom f.hom) ≫ N.linearization =
      M.linearization ≫ ModuleCat.ofHom f.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    exact (N.linearization_tmul 1 (f.hom m)).trans <|
      (by rw [← f.hom_frobenius, ← map_smul] : (1 : S) • N.frobenius (f.hom m) =
        f.hom ((1 : S) • M.frobenius m)).trans (congrArg f.hom (M.linearization_tmul 1 m).symm)
  apply N.linearization_injective_of_hasHeightLE hE hN
  rw [linearization_dividedInverse]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) (M.dividedInverse hE hM x)).trans
    (show f.hom (M.linearization.hom (M.dividedInverse hE hM x)) = _ by
      rw [linearization_dividedInverse, map_smul])

end TauCeti.KisinModule
