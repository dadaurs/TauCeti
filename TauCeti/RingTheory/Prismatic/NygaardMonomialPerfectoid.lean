/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.MonoidAlgebra
public import TauCeti.RingTheory.Prismatic.NygaardMonomialRegular

/-!
# Regular semiperfectoid monomial quotients

Let R be a p-torsion-free integral perfectoid ring, and M a cancellative
additive monoid with bijective multiplication by p. After p-adic
completion of R[M], each monomial quotient is a regular hypersurface
over an integral perfectoid ring. It is p-torsion-free, p-adically
complete, and has surjective Frobenius modulo p.
-/

public section

open Ideal TauCeti.Perfectoid

namespace TauCeti.Prismatic.Nygaard

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [IsCancelAdd M] {p : ℕ}
  [Fact p.Prime] [IsIntegralPerfectoid p R] (hp : IsRegular (p : R))
  (hM : Function.Bijective fun m : M ↦ p • m) (j : M)

local notation "U" => AddMonoidAlgebra R M
local notation "I" => span {(p : U)}
local notation "C" => AdicCompletion I U
local notation "Y" => AdicCompletion.of I U (AddMonoidAlgebra.of' R M j)
local notation "S" => C ⧸ span {Y}

private theorem frobenius_surjective_quotient {A : Type*} [CommRing A]
    [IsIntegralPerfectoid p A] (J : Ideal A) :
    Function.Surjective fun x : (A ⧸ J) ⧸ span {(p : A ⧸ J)} ↦ x ^ p := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, hc⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) b
  refine ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk J c), ?_⟩
  dsimp only
  rw [← map_pow, ← map_pow, eq_comm, Ideal.Quotient.eq, mem_span_singleton,
    ← map_sub, ← map_natCast (Ideal.Quotient.mk J)]
  exact map_dvd _ hc

include hp hM in
/-- Perfectoid cover, regular equation, completeness and the mod p
Frobenius calculation for the ordinary quotient. -/
theorem completedMonomial_presentation :
    IsIntegralPerfectoid p C ∧ IsRegular Y ∧ IsRegular (p : S) ∧
      IsAdicComplete (span {(p : S)}) S ∧
      Function.Surjective fun x : S ⧸ span {(p : S)} ↦ x ^ p := by
  have h : IsIntegralPerfectoid p C :=
    IsIntegralPerfectoid.adicCompletion_natCast_addMonoidAlgebra
      (isRegular_iff_mem_nonZeroDivisors.mp hp) hM
  refine ⟨h, isRegular_completedMonomial hp j, ?_, ?_, frobenius_surjective_quotient _⟩
  · have hr := isRegular_natCast_quotient_completedMonomial_pow hp j 1
    rw [pow_one] at hr
    exact hr
  · have hc := isAdicComplete_quotient_completedMonomial_pow hp j 1
    rw [pow_one] at hc
    exact hc

end TauCeti.Prismatic.Nygaard
