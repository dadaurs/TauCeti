/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Almost isomorphisms and cones in the derived category

The cohomology of a cone controls the kernels and cokernels of the
induced maps on cohomology. In the reverse direction we keep track of
the two annihilators separately, without assuming an idempotent ideal.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated Submodule

universe w u

namespace DerivedCategory.HomologySequence

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (T : Triangle (DerivedCategory (ModuleCat.{u} R))) (hT : T ∈ distTriang _)

local notation "H[" i "]" => homologyFunctor (ModuleCat R) i

include hT

/-- A product of annihilators of the cokernel in degree n and the
kernel in degree n+1 kills the cohomology of the cone in degree n. -/
theorem mul_smul_eq_zero_of_ker_coker (n : ℤ) {a b : R}
    (hc : ∀ z : H[n].obj T.obj₂ ⧸ LinearMap.range (H[n].map T.mor₁).hom, a • z = 0)
    (hk : ∀ z : LinearMap.ker (H[n + 1].map T.mor₁).hom, b • z = 0)
    (x : H[n].obj T.obj₃) : (a * b) • x = 0 := by
  have hx : δ T n (n + 1) rfl x ∈ LinearMap.ker (H[n + 1].map T.mor₁).hom := by
    rw [← (exact₁ T hT n (n + 1)).moduleCat_range_eq_ker]
    exact ⟨x, rfl⟩
  have hbx : b • x ∈ LinearMap.range (H[n].map T.mor₂).hom := by
    rw [(exact₃ T hT n (n + 1)).moduleCat_range_eq_ker, LinearMap.mem_ker, map_smul]
    exact congrArg Subtype.val (hk ⟨_, hx⟩)
  obtain ⟨y, hy⟩ := hbx
  have hay : a • y ∈ LinearMap.range (H[n].map T.mor₁).hom :=
    (Quotient.mk_eq_zero _).mp ((Quotient.mk_smul _ _ _).trans (hc (Submodule.Quotient.mk y)))
  rw [(exact₂ T hT n).moduleCat_range_eq_ker, LinearMap.mem_ker, map_smul] at hay
  rw [mul_smul, ← hy]
  exact hay

/-- An annihilator of the cone in degree n-1 kills the kernel in degree n. -/
theorem isTorsionBySet_ker_of_obj₃ {S : Set R} (n : ℤ)
    (h : Module.IsTorsionBySet R (H[n - 1].obj T.obj₃) S) :
    Module.IsTorsionBySet R (LinearMap.ker (H[n].map T.mor₁).hom) S := by
  intro x a
  obtain ⟨x, hx⟩ := x
  rw [← (exact₁ T hT (n - 1) n).moduleCat_range_eq_ker] at hx
  obtain ⟨y, hy⟩ := hx
  apply Subtype.ext
  change (a : R) • x = 0
  rw [← hy, ← map_smul, @h y a, map_zero]

/-- An annihilator of the cone in degree n kills the cokernel in degree n. -/
theorem isTorsionBySet_coker_of_obj₃ {S : Set R} (n : ℤ)
    (h : Module.IsTorsionBySet R (H[n].obj T.obj₃) S) :
    Module.IsTorsionBySet R (H[n].obj T.obj₂ ⧸ LinearMap.range (H[n].map T.mor₁).hom) S := by
  intro x a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Quotient.mk_smul, Quotient.mk_eq_zero, (exact₂ T hT n).moduleCat_range_eq_ker,
    LinearMap.mem_ker, map_smul]
  exact @h _ a

end DerivedCategory.HomologySequence
