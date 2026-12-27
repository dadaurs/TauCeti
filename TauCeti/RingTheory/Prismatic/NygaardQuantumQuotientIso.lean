/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumFirstQuotient

/-!
# Ring presentation of the first Nygaard quotient

The identification with the completed coordinate quotient intertwines
reduction of Frobenius and shifted evaluation.
-/

public noncomputable section

open Ideal

universe v

namespace TauCeti.Prismatic.Nygaard

variable {S T D : Type v} [CommRing S] [CommRing T] [CommRing D]
  (f : S →+* D) (g : T →+* D) (hg : Function.Injective g)
  (h : Set.range g = Set.range f)

/-- Identify the domain of an embedding with a specified range. -/
def equivRangeOfEq : T ≃+* f.range :=
  RingEquiv.ofBijective (g.codRestrict f.range fun x ↦
    (show g x ∈ Set.range f by rw [← h]; exact Set.mem_range_self _)) (by
      constructor
      · intro x y he
        exact hg (congrArg Subtype.val he)
      · rintro ⟨y, hy⟩
        change y ∈ Set.range f at hy
        rw [← h] at hy
        obtain ⟨x, rfl⟩ := hy
        exact ⟨x, Subtype.ext rfl⟩)

theorem equivRangeOfEq_symm (x : f.range) :
    g ((equivRangeOfEq f g hg h).symm x) = x := by
  exact congrArg Subtype.val ((equivRangeOfEq f g hg h).apply_symm_apply x)

end TauCeti.Prismatic.Nygaard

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
local notation "ψ" => DeltaRing.frobenius p A
local notation "G" => RingHom.comp (Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))) ψ
local notation "X" => span (singleton (variableOne p K))

local notation "B" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)

local notation "N" => fil ψ Q.ideal 1

theorem fil_one_eq_ker (o : Q.Orientation) :
    N = RingHom.ker ((Ideal.Quotient.mk (span {o.gen})).comp ψ) := by
  ext x
  rw [mem_fil_iff, pow_one, o.ideal_eq, RingHom.mem_ker, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The quotient by the first Nygaard ideal, as a completed ring. -/
def firstQuotientEquiv : (A ⧸ N) ≃+* B :=
  (Ideal.quotEquivOfEq (fil_one_eq_ker (δ))).trans
    ((RingHom.quotientKerEquivRange G).trans
      (equivRangeOfEq G (b.completedEval ht) (b.completedEval_injective hR ht)
        (b.completedEval_range hR ht)).symm)

theorem firstQuotientEquiv_mk (x : A) :
    b.completedEval ht (b.firstQuotientEquiv hR ht (Ideal.Quotient.mk N x)) = G x := by
  exact equivRangeOfEq_symm G (b.completedEval ht) (b.completedEval_injective hR ht)
    (b.completedEval_range hR ht) ((G).rangeRestrict x)

end TauCeti.Prism.Hom.QuantumBasis
