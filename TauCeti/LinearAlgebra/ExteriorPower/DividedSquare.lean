/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.LinearAlgebra.TensorSquare
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor
import TauCeti.RingTheory.DividedPowerAlgebra.LowDegree
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The kernel of the projection onto the exterior square

For a projective module the kernel of the wedge projection consists of the
flip-invariant tensors, hence agrees with the divided square. The proof uses
polarization of the second divided power and works in characteristic two.
-/

public noncomputable section

open DividedPowerAlgebra
open scoped TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace DividedPowerAlgebra

/-- The second divided powers span the homogeneous piece of weight two. -/
theorem homogeneousSubmodule_two_eq_span :
    homogeneousSubmodule (R := R) (M := M) 2 =
      Submodule.span R (Set.range (dp R 2 : M → DividedPowerAlgebra R M)) := by
  refine le_antisymm (homogeneousSubmodule_le_iff.mpr ?_)
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr (dp_mem_homogeneousSubmodule 2)))
  have mem (x : M) : dp R 2 x ∈ Submodule.span R (Set.range (dp R 2)) :=
    Submodule.subset_span ⟨x, rfl⟩
  intro l hl
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    have h := prod_dp_mem_homogeneousSubmodule (R := R) l
    by_cases ha : a.1 = 0
    · rw [ha, dp_zero, one_mul]
      exact ih (by omega)
    by_cases hb : a.1 = 1
    · rw [show (l.map Prod.fst).sum = 1 by omega, homogeneousSubmodule_one_eq_range] at h
      obtain ⟨y, hy⟩ := h
      rw [← hy, embed_def, hb]
      have e : dp R 1 a.2 * dp R 1 y = dp R 2 (a.2 + y) - dp R 2 a.2 - dp R 2 y := by
        rw [dp_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [Finset.sum_range_succ, dp_zero]
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (mem _) (mem _)) (mem _)
    rw [show (l.map Prod.fst).sum = 0 by omega] at h
    have h' := DirectSum.decompose_of_mem_same _ h
    rw [coe_decompose_apply_zero] at h'
    rw [← h', show a.1 = 2 by omega, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ _ (mem _)

end DividedPowerAlgebra

namespace exteriorPower

/-- For projective modules the kernel of the wedge projection is the fixed submodule
of the flip, without assuming that two is invertible. -/
theorem ker_wedgeTwo [Module.Projective R M] :
    LinearMap.ker (wedgeTwo (R := R) (M := M)) = TauCeti.symmetricTensors R M := by
  apply le_antisymm
  · intro t ht
    rw [TauCeti.mem_symmetricTensors]
    have h := DFunLike.congr_fun (antisymmetrizeTwo_comp_wedgeTwo (R := R) (M := M)) t
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp ht, map_zero, LinearMap.sub_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap] at h
    exact (sub_eq_zero.mp h.symm).symm
  intro t ht
  let e := (symmetricTensorEquiv R M 2).trans (TensorPower.symmetricTensorsTwoEquiv R M)
  obtain ⟨x, hx⟩ := e.surjective ⟨t, ht⟩
  have he : (e x).val = t := congrArg Subtype.val hx
  rw [← he, LinearMap.mem_ker]
  change wedgeTwo (e x).val = 0
  unfold e
  rw [LinearEquiv.trans_apply, TensorPower.coe_symmetricTensorsTwoEquiv_apply,
    symmetricTensorEquiv_apply, coe_symmetricTensorMap_apply]
  let f := wedgeTwo ∘ₗ (TauCeti.tensorProductEquivTensorSquare R M).symm.toLinearMap ∘ₗ
    (DividedPowerAlgebra.toTensorPower (R := R) (M := M) 2)
  suffices h : f = 0 from DFunLike.congr_fun h x
  apply LinearMap.ext
  rintro ⟨y, hy⟩
  have hs := homogeneousSubmodule_two_eq_span.le hy
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    change wedgeTwo ((TauCeti.tensorProductEquivTensorSquare R M).symm
      (DividedPowerAlgebra.toTensorPower 2 ⟨dp R 2 m, dp_mem_homogeneousSubmodule 2 m⟩)) = 0
    rw [DividedPowerAlgebra.toTensorPower_dp, TauCeti.tensorProductEquivTensorSquare_symm_tprod, wedgeTwo_tmul,
      ιMulti_two_self]
  | zero => exact map_zero f
  | add a b ha hb ih₁ ih₂ =>
    have ha' := homogeneousSubmodule_two_eq_span.ge ha
    have hb' := homogeneousSubmodule_two_eq_span.ge hb
    exact (map_add f ⟨a, ha'⟩ ⟨b, hb'⟩).trans
      ((congrArg₂ (· + ·) (ih₁ ha') (ih₂ hb')).trans (zero_add _))
  | smul r a ha ih =>
    have ha' := homogeneousSubmodule_two_eq_span.ge ha
    exact (map_smul f r ⟨a, ha'⟩).trans
      ((congrArg (r • ·) (ih ha')).trans (smul_zero _))

variable (R M) in
/-- The kernel of the wedge projection is the divided square of a projective module. -/
def wedgeTwoKerEquiv [Module.Projective R M] :
    LinearMap.ker (wedgeTwo (R := R) (M := M)) ≃ₗ[R]
      homogeneousSubmodule (R := R) (M := M) 2 :=
  (LinearEquiv.ofEq _ _ ker_wedgeTwo).trans
    ((TensorPower.symmetricTensorsTwoEquiv R M).symm.trans (symmetricTensorEquiv R M 2).symm)

end exteriorPower
