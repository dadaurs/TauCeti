/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Prismatic.Transversal
public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.Quotient.Regular
import TauCeti.RingTheory.PicardGroup.Submodule

/-!
# Saturation of the Nygaard filtration on a transversal prism

For a transversal prism with ideal `J`, every Nygaard quotient is p-torsion-free.
Every Nygaard step is saturated with respect to `J` and hence meets each power
of `J` in its product with that power. This does not require an orientation.
-/

public section

namespace TauCeti.Prism.IsTransversal

open Ideal Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (hP : P.IsTransversal)

local notation "φ" => DeltaRing.frobenius p B
local notation "J" => Prism.ideal P
local notation "N" => fil φ J

include hP

/-- Cancellation of `p` in every Nygaard quotient. -/
theorem isLeftRegular_natCast_quotient_nygaard (n : ℕ) :
    IsLeftRegular (p : B ⧸ N n) := by
  have h := hP.isLeftRegular_natCast_quotient_ideal_pow n
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.isLeftRegular_mk_iff] at h ⊢
  intro a ha
  rw [mem_fil_iff, map_mul, map_natCast] at ha
  exact mem_fil_iff.mpr (h _ ha)

/-- Saturation by the prism ideal in all degrees. The prism relation implies that
`p^(n+r)` belongs to `J^n + φ(J)^r`. -/
theorem colon_nygaard_ideal_pow (n r : ℕ) :
    (N n).colon ((J ^ r : Ideal B) : Set B) = N n := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_colon
  have h : span {x} * J ^ r ≤ N n :=
    Ideal.span_singleton_mul_le_iff.mpr (Submodule.mem_colon.mp hx)
  rw [fil_def, ← Ideal.map_le_iff_le_comap, Ideal.map_mul, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_mul_le_iff] at h
  have hp : (p : B) ^ (n + r) ∈ J ^ n ⊔ (Ideal.map φ J) ^ r :=
    Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow P.natCast_mem_sup _)
  have hr := (hP.isLeftRegular_natCast_quotient_ideal_pow n).pow (n + r)
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.isLeftRegular_mk_iff] at hr
  rw [mem_fil_iff]
  apply hr (φ x)
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hp
  rw [← he, add_mul, mul_comm b]
  exact add_mem (Ideal.mul_mem_right _ _ ha) (h b hb)

/-- In every bidegree the intersection of the two ideals is their product. -/
theorem ideal_pow_inf_nygaard (r n : ℕ) : J ^ r ⊓ N n = J ^ r * N n := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.mul_le_inf
  let y : (J ^ r : Ideal B) := ⟨x, hx.1⟩
  apply (Ideal.forall_dual_apply_mem_iff_mem_mul (J ^ r) (y := y)).mp
  intro f
  rw [← hP.colon_nygaard_ideal_pow n r]
  refine Submodule.mem_colon.mpr fun z hz ↦ ?_
  have he : z • y = x • (⟨z, hz⟩ : (J ^ r : Ideal B)) := Subtype.ext (mul_comm z x)
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, he, map_smul, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ hx.2

omit hP in
private theorem regular_grade {n : ℕ} {a : B}
    (ha : IsLeftRegular (Ideal.Quotient.mk (N (n + 1)) a)) :
    IsSMulRegular (gr φ J n) a := by
  apply (injective_iff_map_eq_zero (LinearMap.lsmul B (gr φ J n) a)).mpr
  intro z hz
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    change a • (Submodule.Quotient.mk x : gr φ J n) = 0 at hz
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.Quotient.isLeftRegular_mk_iff.mp ha x hz

/-- There is no p-torsion in any Nygaard grade. -/
theorem isSMulRegular_natCast_nygaard_gr (n : ℕ) :
    IsSMulRegular (gr φ J n) (p : B) := by
  apply regular_grade
  rw [map_natCast]
  exact hP.isLeftRegular_natCast_quotient_nygaard _

/-- In an orientation, powers of the generator cancel modulo every Nygaard step. -/
theorem isLeftRegular_generator_quotient_nygaard {d : B} (hd : J = span {d}) (n : ℕ) :
    IsLeftRegular (Ideal.Quotient.mk (N n) d) := by
  rw [Ideal.Quotient.isLeftRegular_mk_iff]
  intro a ha
  have hc := hP.colon_nygaard_ideal_pow n 1
  rw [pow_one] at hc
  rw [← hc]
  have hmem : a ∈ (N n).colon ((span {d} : Ideal B) : Set B) :=
    Ideal.mem_colon_span_singleton.mpr (by rwa [mul_comm])
  rwa [← hd] at hmem

/-- The prism generator is regular on the graded module. -/
theorem isSMulRegular_generator_nygaard_gr {d : B} (hd : J = span {d}) (n : ℕ) :
    IsSMulRegular (gr φ J n) d :=
  regular_grade (hP.isLeftRegular_generator_quotient_nygaard hd _)

end TauCeti.Prism.IsTransversal
