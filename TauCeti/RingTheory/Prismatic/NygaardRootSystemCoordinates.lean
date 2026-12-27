/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRootSystemPolynomial
public import TauCeti.RingTheory.Polynomial.ExpandBasis

/-!
# Coordinates of extended polynomial ideals

A polynomial is in the principal ideal extended along `X ↦ X^p` precisely when each
coefficient polynomial in one residue class is in the original ideal.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal _root_.Polynomial

variable {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)

local notation "F" => ((expand R p) : R[X] →+* R[X])

/-- Collect the coefficients in degrees congruent to `i` modulo `p`. -/
def expandCoord (i : Fin p) (f : R[X]) : R[X] :=
  let : Module R[X] R[X] := (expand R p).toRingHom.toAlgebra.toModule
  (TauCeti.Polynomial.expandBasis R hp).repr f i

theorem coeff_expandCoord (i : Fin p) (f : R[X]) (k : ℕ) :
    (expandCoord hp i f).coeff k = f.coeff (k * p + i) :=
  TauCeti.Polynomial.expandBasis_repr_coeff R hp f i k

theorem expandCoord_sub (i : Fin p) (f g : R[X]) :
    expandCoord hp i (f - g) = expandCoord hp i f - expandCoord hp i g := by
  ext k
  rw [coeff_expandCoord, coeff_sub, coeff_sub, coeff_expandCoord, coeff_expandCoord]

theorem expandCoord_mul (i : Fin p) (f g : R[X]) :
    expandCoord hp i (F f * g) = f * expandCoord hp i g := by
  let : Module R[X] R[X] := (expand R p).toRingHom.toAlgebra.toModule
  let b := TauCeti.Polynomial.expandBasis R hp
  exact congrArg (fun v : Fin p →₀ R[X] ↦ v i) (b.repr.map_smul f g)

theorem expandCoord_X_pow (i j : Fin p) :
    expandCoord hp i ((X : R[X]) ^ (j : ℕ)) = if i = j then 1 else 0 := by
  let : Module R[X] R[X] := (expand R p).toRingHom.toAlgebra.toModule
  let b := TauCeti.Polynomial.expandBasis R hp
  rw [← TauCeti.Polynomial.expandBasis_apply R hp j]
  change b.repr (b j) i = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

theorem expandCoord_expand (i : Fin p) (f : R[X]) :
    expandCoord hp i (F f) = if i.val = 0 then f else 0 := by
  have h := expandCoord_mul hp i f (X ^ ((⟨0, hp⟩ : Fin p) : ℕ))
  rw [expandCoord_X_pow] at h
  simpa [Fin.ext_iff, eq_comm] using h

theorem sum_expandCoord (f : R[X]) :
    ∑ i : Fin p, F (expandCoord hp i f) * X ^ (i : ℕ) = f := by
  let : Module R[X] R[X] := (expand R p).toRingHom.toAlgebra.toModule
  have h := (TauCeti.Polynomial.expandBasis R hp).sum_repr f
  simp only [TauCeti.Polynomial.expandBasis_apply] at h
  exact h

theorem dvd_expand_iff_coords (d f : R[X]) :
    F d ∣ f ↔ ∀ i : Fin p, d ∣ expandCoord hp i f := by
  constructor
  · rintro ⟨g, rfl⟩ i
    rw [expandCoord_mul]
    exact dvd_mul_right _ _
  intro h
  rw [← sum_expandCoord hp f]
  exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (map_dvd F (h i)) _

end TauCeti.Prismatic.Nygaard
