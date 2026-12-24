/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.PiTensorProduct

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfect.Basic

/-!
# Indexed tensor products of perfect rings

Let `R` be a perfect ring of exponential characteristic `p` and let `A i` be a family of perfect
`R`-algebras. Then the indexed tensor product `⨂[R] i, A i` is perfect: its `p`-th root is
`⨂ₜ a i ↦ ⨂ₜ (a i) ^ (1 / p)`. This is the indexed version of
`Algebra.TensorProduct.perfectRing`; the index type is arbitrary.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {ι R : Type*} {A : ι → Type*} [CommSemiring R] [∀ i, CommSemiring (A i)]
  [∀ i, Algebra R (A i)] (p : ℕ) [ExpChar R p] [PerfectRing R p] [∀ i, PerfectRing (A i) p]

section PthRoot

variable [∀ i, ExpChar (A i) p]

omit [ExpChar R p] [PerfectRing R p] [CommSemiring R] [∀ i, Algebra R (A i)] in
/-- Taking `p`-th roots in every slot commutes with changing the entry of one slot. -/
private theorem frobeniusEquiv_symm_update [DecidableEq ι] (a : ∀ i, A i) (i : ι) (x : A i) :
    (fun j ↦ (frobeniusEquiv (A j) p).symm (Function.update a i x j)) =
      Function.update (fun j ↦ (frobeniusEquiv (A j) p).symm (a j)) i
        ((frobeniusEquiv (A i) p).symm x) :=
  funext fun j ↦ Function.apply_update (fun j ↦ (frobeniusEquiv (A j) p).symm) a i x j

/-- The `p`-th root of `⨂[R] i, A i`, as an additive map. -/
private noncomputable def pthRoot : (⨂[R] i, A i) →+ ⨂[R] i, A i :=
  liftAddHom (fun x ↦ (frobeniusEquiv R p).symm x.1 •
      tprod R fun i ↦ (frobeniusEquiv (A i) p).symm (x.2 i))
    (fun r a i hi ↦ by rw [(tprod R).map_coord_zero i (by simp [hi]), smul_zero])
    (fun a ↦ by simp)
    (fun r a i x y ↦ by
      simp only [frobeniusEquiv_symm_update, map_add, MultilinearMap.map_update_add, smul_add])
    (fun r s a ↦ by simp [add_smul])
    (fun r a i s ↦ by
      simp only [frobeniusEquiv_symm_update, TauCeti.frobeniusEquiv_symm_smul,
        MultilinearMap.map_update_smul, Function.update_eq_self, map_mul, mul_smul,
        RingHom.id_apply]
      rw [smul_comm])

/-- The `p`-th root on multiples of pure tensors. -/
private theorem pthRoot_smul_tprod (r : R) (a : ∀ i, A i) :
    pthRoot p (r • tprod R a) = (frobeniusEquiv R p).symm r •
      tprod R fun i ↦ (frobeniusEquiv (A i) p).symm (a i) := by
  rw [← tprodCoeff_eq_smul_tprod]
  exact AddCon.lift_coe _ _

end PthRoot

/-- An indexed tensor product of perfect algebras over a perfect ring is perfect. -/
instance perfectRing : PerfectRing (⨂[R] i, A i) p := by
  obtain _ | ⟨hp⟩ := ‹ExpChar R p›
  · infer_instance
  have : Fact p.Prime := ⟨hp⟩
  rcases subsingleton_or_nontrivial (⨂[R] i, A i) with _ | _
  · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩⟩
  have : CharP (⨂[R] i, A i) p := TauCeti.charP_of_ringHom_of_prime (algebraMap R _) p
  have : ExpChar (⨂[R] i, A i) p := .prime hp
  have (i : ι) : ExpChar (A i) p := by
    have : Nontrivial (A i) := by
      refine not_subsingleton_iff_nontrivial.mp fun _ ↦ one_ne_zero (α := ⨂[R] i, A i) ?_
      exact (tprod R).map_coord_zero i (Subsingleton.elim _ _)
    have : CharP (A i) p := TauCeti.charP_of_ringHom_of_prime (algebraMap R _) p
    exact .prime hp
  have tprod_pow (a : ∀ i, A i) : tprod R a ^ p = tprod R fun i ↦ a i ^ p :=
    (map_pow (tprodMonoidHom R) a p).symm
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨pthRoot p, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · beta_reduce
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      simp only [smul_pow, tprod_pow, pthRoot_smul_tprod, frobeniusEquiv_symm_pow]
    | add x y hx hy => rw [add_pow_expChar, map_add, hx, hy]
  · beta_reduce
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      simp only [pthRoot_smul_tprod, smul_pow, tprod_pow, frobeniusEquiv_symm_pow_p]
    | add x y hx hy => rw [map_add, add_pow_expChar, hx, hy]

end PiTensorProduct
