/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumBasis
import Mathlib.Algebra.MonoidAlgebra.Basic

-- Evaluate the original variable as the exponent one.
import all TauCeti.RingTheory.Prismatic.NygaardRootExponents
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights

/-!
# The original coordinate in the twisted reduction

The coordinate `X` maps to `Y^p` and its fractional powers are
evaluated on the shifted root system. The polynomial map descends
through the quotient by `X`. The low-weight values agree with the
images of the raw quantum basis vectors.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

universe v

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {p : ℕ} [NeZero p]

/-- The coordinate before adjoining any roots. -/
abbrev variableOne (p : ℕ) [NeZero p] (R : Type*) [CommRing R] :=
  of' R (exponents p) (fraction p 0 1)

theorem weight_one : weight (fraction p 0 1) = 1 := by
  change ⌊((1 : ℕ) / (p : ℚ) ^ 0)⌋₊ = 1
  simp

theorem variableOne_dvd_single {R : Type*} [CommRing R] (i : exponents p)
    (hi : weight i ≠ 0) (r : R) :
    variableOne p R ∣ AddMonoidAlgebra.single i r := by
  obtain ⟨j, _, hj⟩ := exists_remainder i
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [hn, succ_nsmul, ← add_assoc, add_comm] at hj
  refine ⟨AddMonoidAlgebra.single (j + n • fraction p 0 1) r, ?_⟩
  change _ = AddMonoidAlgebra.single _ (1 : R) * AddMonoidAlgebra.single _ _
  rw [single_mul_single, one_mul, hj]

end TauCeti.Prismatic.Nygaard.Coordinate

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation) (Y : Perfection A p)

local notation "ψ" => DeltaRing.frobenius p A
local notation "δ" => d.map f
local notation "K" => (R ⧸ span (singleton d.gen))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))
local notation "T" => AddMonoidAlgebra K (exponents p)

/-- Map of ordinary coefficient rings modulo the orientation. -/
def coordinateCoefficients : K →+* L :=
  Ideal.quotientMap _ f.toRingHom (map_le_iff_le_comap.mp (by
    rw [Ideal.map_span, Set.image_singleton]
    exact le_rfl))

theorem coordinateCoefficients_mk (r : R) :
    f.coordinateCoefficients d (Ideal.Quotient.mk _ r) = π (f r) := by rfl

/-- The variable of exponent `i` maps to the reduction of `Y^(pi)`. -/
def coordinateEval : T →+* L :=
  letI := (f.coordinateCoefficients d).toAlgebra
  (AddMonoidAlgebra.lift K L (exponents p)
    { toFun := fun a ↦ π (ψ (value Y a.toAdd))
      map_one' := by
        change π (ψ (value Y 0)) = 1
        rw [value_zero, map_one, map_one]
      map_mul' := fun a b ↦ by
        change π (ψ (value Y (a.toAdd + b.toAdd))) = _
        rw [value_add, map_mul, map_mul] }).toRingHom

theorem coordinateEval_single (i : exponents p) (r : K) :
    f.coordinateEval d Y (single i r) = f.coordinateCoefficients d r * π (ψ (value Y i)) := by
  let := (f.coordinateCoefficients d).toAlgebra
  unfold coordinateEval
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_single, Algebra.smul_def]
  rfl

variable {f d Y} [Algebra R A] {q : R} {u : exponents p → A}
  (b : f.QuantumBasis d q Y u) (ht : Q.IsTransversal)

include b ht in
theorem QuantumBasis.variableOne_mem_ker :
    variableOne p K ∈ RingHom.ker (f.coordinateEval d Y) := by
  obtain ⟨x, hx, _⟩ := b.existsUnique_divided_variable ht
  rw [RingHom.mem_ker]
  change f.coordinateEval d Y (single (fraction p 0 1) 1) = 0
  rw [coordinateEval_single, value_fraction, pow_one, frobenius_roots ht, hx, map_one,
    one_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact dvd_mul_right _ _

include b in
theorem QuantumBasis.coordinateEval_low (i : exponents p) (hi : weight i = 0) (r : R) :
    f.coordinateEval d Y (single i (Ideal.Quotient.mk _ r)) = π (f r * ψ (u i)) := by
  have h := b.monomial i
  rw [hi, qFactorial_zero, one_mul] at h
  rw [coordinateEval_single, coordinateCoefficients_mk, ← h, map_mul]

include b ht in
theorem QuantumBasis.coordinateEval_high (i : exponents p) (hi : weight i ≠ 0) (r : K) :
    f.coordinateEval d Y (single i r) = 0 :=
  RingHom.mem_ker.mp (Ideal.mem_of_dvd _ (variableOne_dvd_single i hi r)
    (b.variableOne_mem_ker ht))

end TauCeti.Prism.Hom
