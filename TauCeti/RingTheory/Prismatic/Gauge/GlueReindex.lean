/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueShift
public import TauCeti.RingTheory.Prismatic.Gauge.Action
import TauCeti.RingTheory.Prismatic.Gauge.RingMonomial

/-!
# The Rees module of a twist

The grading changes by translation, but the underlying Rees module is
canonically isomorphic to the old one. We check both generators and
deduce linearity for the whole ring.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.Diagram

attribute [local instance] reesModule

variable {W : Type*} [CommRing W] {p : ℕ} (D : Diagram W p) (s : ℤ)

/-- Reindexing a finite sum by translating its support. -/
def forgetTwist : (D.twist s).Total ≃ₗ[W] D.Total :=
  (DirectSum.lequivCongrLeft W (M := D.M) (Equiv.addLeft s).symm).symm

theorem forgetTwist_incl (i : ℤ) (x : (D.twist s).M i) :
    D.forgetTwist s ((D.twist s).incl i x) = D.incl (s + i) x :=
  DirectSum.lequivCongrLeft_symm_lof W (M := D.M) (h := (Equiv.addLeft s).symm)

theorem forgetTwist_t (x : (D.twist s).Total) :
    D.forgetTwist s (Gauge.t W p • x) = Gauge.t W p • D.forgetTwist s x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | of i x =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    change D.forgetTwist s (Gauge.t W p • (D.twist s).incl (j + 1) x) =
      Gauge.t W p • D.forgetTwist s ((D.twist s).incl (j + 1) x)
    rw [t_smul_incl, forgetTwist_incl, forgetTwist_incl]
    exact ((D.t_smul_incl (s + j) (D.shiftSucc s j x)).symm.trans
      (congrArg (Gauge.t W p • ·) (D.map_shiftSucc D.incl s j x)))

theorem forgetTwist_u (x : (D.twist s).Total) :
    D.forgetTwist s (Gauge.u W p • x) = Gauge.u W p • D.forgetTwist s x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | of i x =>
    change D.forgetTwist s (Gauge.u W p • (D.twist s).incl i x) =
      Gauge.u W p • D.forgetTwist s ((D.twist s).incl i x)
    rw [u_smul_incl, forgetTwist_incl, forgetTwist_incl]
    exact (D.map_shiftSucc_symm D.incl s i (D.u _ x)).trans (D.u_smul_incl _ x).symm

/-- Forgetting the grading identifies a twist with the original Rees module. -/
def twistTotal : (D.twist s).Total ≃ₗ[ReesRing W p] D.Total where
  __ := (D.forgetTwist s).toAddEquiv
  map_smul' r x := by
    change D.forgetTwist s (r • x) = r • D.forgetTwist s x
    induction r using rees_induction W p generalizing x with
    | constant a => rw [algebraMap_smul, algebraMap_smul, map_smul]
    | add _ _ ha hb => rw [add_smul, map_add, ha, hb, add_smul]
    | mul_t a ha => rw [mul_smul, ha, forgetTwist_t, mul_smul]
    | mul_u a ha => rw [mul_smul, ha, forgetTwist_u, mul_smul]

theorem twistTotal_incl (i : ℤ) (x : (D.twist s).M i) :
    D.twistTotal s ((D.twist s).incl i x) = D.incl (s + i) x :=
  D.forgetTwist_incl s i x

end TauCeti.Prismatic.Gauge.Diagram
