/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumKernel
public import TauCeti.RingTheory.Prismatic.NygaardEvaluationRange

/-!
# Range of quantum evaluation and the first Nygaard quotient

Work before completion with the quotient of the monoid algebra by
the variable. Every polynomial value belongs to the Frobenius image,
and the polynomial values approximate that image with errors divisible
by `p` inside the image. The special fibre kernel calculation gives
reflection of divisibility on this quotient.
-/

public noncomputable section

open Ideal AddMonoidAlgebra
open scoped Pointwise

universe v

namespace TauCeti.Prism.Hom.QuantumBasis

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} {q : R} {Y : Perfection A p} {u : exponents p → A}
  (b : f.QuantumBasis d q Y u) (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "δ" => d.map f
local notation "K" => (R ⧸ span (singleton d.gen))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "T" => AddMonoidAlgebra K (exponents p)
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "E" => f.coordinateEval d Y


local notation "ψ" => DeltaRing.frobenius p A
local notation "G" => RingHom.comp (Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))) ψ
local notation "X" => span (singleton (variableOne p K))

/-- The shifted evaluation on the ordinary quotient by the original coordinate. -/
def evalQuotient : (T ⧸ X) →+* L :=
  Ideal.Quotient.lift _ E (by
    change X ≤ RingHom.ker E
    rw [span_singleton_le_iff_mem]
    exact b.variableOne_mem_ker ht)

theorem evalQuotient_mk (a : T) :
    b.evalQuotient ht (Ideal.Quotient.mk X a) = E a := by rfl

include hR in
theorem evalQuotient_reflects (a : T ⧸ X) :
    (p : L) ∣ b.evalQuotient ht a → (p : T ⧸ X) ∣ a := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [b.evalQuotient_mk, b.coordinateEval_mem hR ht]
  intro hz
  obtain ⟨t, h, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r, rfl⟩ := mem_span_singleton.mp h
  rw [map_add, map_mul, map_natCast, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
  exact dvd_mul_right _ _

include hR in
theorem evalQuotient_in_range (a : T ⧸ X) : ∃ y, G y = b.evalQuotient ht a := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [b.evalQuotient_mk]
  change E z ∈ (G).range
  obtain hh := sum_coeff_single z
  rw [← hh, Finsupp.sum, map_sum]
  refine Subring.sum_mem _ fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z.coeff i)
  obtain ⟨s, rfl⟩ := hR.bijective.surjective r
  rw [← hr, coordinateEval_single, coordinateCoefficients_mk, f.map_frobenius]
  refine ⟨f s * value Y i, ?_⟩
  rw [RingHom.comp_apply, map_mul, map_mul]

include hR in
theorem evalQuotient_approx (z : A) :
    ∃ a y, G z = b.evalQuotient ht a + (p : L) * G y := by
  obtain ⟨e, c, hd⟩ := b.diagonal hR ht
  have hm (x : A) (hx : x ∈ Submodule.span R (Set.range u)) : G x ∈ (b.evalQuotient ht).range := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      by_cases h : weight i = 0
      · refine ⟨Ideal.Quotient.mk X (single i (Ideal.Quotient.mk _ 1)), ?_⟩
        rw [b.evalQuotient_mk, b.coordinateEval_low i h, map_one, one_mul]
        rfl
      · have he : G (u i) = 0 := by
          rw [RingHom.comp_apply, hd.frobenius, Ideal.Quotient.eq_zero_iff_mem,
            mem_span_singleton]
          exact (dvd_pow_self _ h).mul_right _
        rw [he]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, ← b.base, map_mul]
      refine mul_mem ?_ hx
      refine ⟨Ideal.Quotient.mk X (single 0 (Ideal.Quotient.mk _ (DeltaRing.frobenius p R r))),
        ?_⟩
      rw [b.evalQuotient_mk, coordinateEval_single, coordinateCoefficients_mk,
        value_zero, map_one, map_one, mul_one, f.map_frobenius]
      rfl
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (hd.presentation.generate (Submodule.mem_top (x := z)))
  obtain ⟨a, ha⟩ := hm x hx
  obtain ⟨_, ⟨l, _, rfl⟩, _, ⟨y, _, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
  have he : G (algebraMap R A e) = 0 := by
    rw [RingHom.comp_apply, hd.presentation.image_preimage, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  refine ⟨a, y, ?_⟩
  change G (x + (e • l + (p : R) • y)) = _
  rw [map_add, map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, he,
    zero_mul, zero_add, map_natCast, map_natCast, ha]

end TauCeti.Prism.Hom.QuantumBasis
