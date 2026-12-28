/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedAlmost

/-!
# Almost acyclic cones and derived décalage

A bound on the cohomology of a cone controls both obstructions in
BMS1 Lemma 8.11. In particular the same ideal suffices for kernel and
cokernel, without replacing it by its square or requiring idempotence.
-/

public section

open CategoryTheory Pretriangulated Submodule

universe u w

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {I : Ideal R} (T : Triangle (DerivedCategory (ModuleCat.{u} R))) (hT : T ∈ distTriang _)

local notation "H[" i "]" => homologyFunctor (ModuleCat R) i

include hT

theorem isTorsionBySet_ker_of_cone (n : ℤ)
    (hz : Module.IsTorsionBySet R (H[n - 1].obj T.obj₃) I) :
    Module.IsTorsionBySet R (LinearMap.ker (H[n].map T.mor₁).hom) I := by
  intro x a
  obtain ⟨z, hz'⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (HomologySequence.exact₁ T hT (n - 1) n (sub_add_cancel n 1)) x.val x.property
  apply Subtype.ext
  change (a : R) • x.val = 0
  rw [← hz', ← map_smul, @hz z a, map_zero]

theorem isTorsionBySet_coker_of_cone (n : ℤ)
    (hz : Module.IsTorsionBySet R (H[n].obj T.obj₃) I) :
    Module.IsTorsionBySet R (H[n].obj T.obj₂ ⧸ LinearMap.range (H[n].map T.mor₁).hom) I := by
  intro x a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  apply (ShortComplex.moduleCat_exact_iff _).mp (HomologySequence.exact₂ T hT n)
  change H[n].map T.mor₂ ((a : R) • x) = 0
  rw [map_smul]
  exact @hz _ a

theorem isIso_principalDecalage_map_of_cone {f : R} (hf : IsRegular f) (hi : f ∈ I)
    (hz : ∀ n, Module.IsTorsionBySet R (H[n].obj T.obj₃) I)
    (hM : ∀ n, torsionBySet R (H[n].obj T.obj₁) I = ⊥)
    (hQ : ∀ n, torsionBySet R (QuotSMulTop f (H[n].obj T.obj₁)) I = ⊥) :
    IsIso ((principalDecalage hf).map T.mor₁) :=
  isIso_principalDecalage_map_of_isTorsionBySet hf T.mor₁ hi
    (fun n ↦ isTorsionBySet_ker_of_cone T hT n (hz _))
    (fun n ↦ isTorsionBySet_coker_of_cone T hT n (hz _)) hM hQ

end DerivedCategory
