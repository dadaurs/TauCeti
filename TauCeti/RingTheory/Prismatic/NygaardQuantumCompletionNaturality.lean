/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionSquare
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionPrecision
import TauCeti.RingTheory.AdicCompletion.Basic

-- Unfold the coordinate equivalence to apply the general comparison.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionSteps

/-!
# Naturality of completed divided coordinates

The map on reductions is given by coefficientwise extension on
the restricted families, so in particular it commutes with finite
truncation. Injectivity on completed coefficients detects membership
in each integral divided image.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R S A B : Type v}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  (h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom)
  (d : P₀.Orientation)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map k) j
local notation "K" => (R ⧸ span (singleton d.gen))
local notation "K'" => (S ⧸ span (singleton (Orientation.gen (d.map k))))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "L'" => (B ⧸ span (singleton (Orientation.gen ε)))
local notation "T" => AddMonoidAlgebra K (exponents p)
local notation "T'" => AddMonoidAlgebra K' (exponents p)
local notation "X" => span (singleton (variableOne p K))
local notation "X'" => span (singleton (variableOne p K'))
local notation "C" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)
local notation "C'" => AdicCompletion (span (singleton (p : T' ⧸ X'))) (T' ⧸ X')
local notation "σ" => k.coordinateCoefficients d
local notation "τ" => mapCompletedQuotient p (σ)
local notation "F" => f.mapCoordinateReduction h d

variable [Algebra R A] [Algebra S B] {q : R} {q' : S}
  {Y : Perfection A p} {u : exponents p → A} {u' : exponents p → B}
  (b : i.QuantumBasis d q Y u)
  (c : j.QuantumBasis (d.map k) q' (mapRoots f.toRingHom Y) u')
  (hP : P.IsTransversal) (hQ : Q.IsTransversal)
  (hR : DeltaRing.IsPerfect p R) (hS : DeltaRing.IsPerfect p S)
  {x : A} (hx : Y.val 0 ^ p = (d.map i).gen * x)

local notation "hx'" => f.map_divided_variable h d hx
local notation "E" => b.dividedCoordinates hR hP hx
local notation "E'" => c.dividedCoordinates hS hQ (hx')
local notation "W" => b.dividedImageOver hR hP
local notation "W'" => c.dividedImageOver hS hQ

theorem map_dividedCoordinates (z : L) (l : ℕ) :
    (E' (F z) : ℕ → C') l = τ ((E z : ℕ → C) l) := by
  let := (b.completedEval hP).toAlgebra
  let := (c.completedEval hQ).toAlgebra
  let := (IsAdicComplete.span_natCast_iff (R := C) (S := L) p).mpr
    (QuantumBasis.complete_reduction hP (δ))
  let := (IsAdicComplete.span_natCast_iff (R := C') (S := L') p).mpr
    (QuantumBasis.complete_reduction hQ (ε))
  exact familyCoordinates_map (g := b.dividedPower hP hx) (w := c.dividedPower hQ (hx')) p
    (QuantumBasis.regular_reduction hP (δ)) (b.dividedPower_coefficients hR hP hx)
    (b.dividedPower_span_mod hR hP hx) (QuantumBasis.regular_reduction hQ (ε))
    (c.dividedPower_coefficients hS hQ (hx')) (c.dividedPower_span_mod hS hQ (hx'))
    (τ) (F) (f.map_completedEval h d b c hP hQ) (f.map_dividedPower h d b c hP hQ hx) z l

theorem map_truncateDivided (n : ℕ) (z : L) :
    F (b.truncateDivided hR hP hx n z : L) =
      (c.truncateDivided hS hQ (hx') n (F z) : L') := by
  let := (c.completedEval hQ).toAlgebra
  apply (E').injective
  refine Subtype.ext (funext fun l ↦ ?_)
  rw [f.map_dividedCoordinates h d b c hP hQ hR hS hx, b.truncateDivided_apply,
    c.truncateDivided_apply, f.map_dividedCoordinates h d b c hP hQ hR hS hx]
  split
  · rfl
  · exact map_zero _

include b c hP hQ hR hS hx

theorem map_dividedImage_mem (n : ℕ) (z : L) (hz : z ∈ (δ).dividedImage n) :
    F z ∈ (ε).dividedImage n := by
  apply (c.mem_dividedImage_iff_coordinates hS hQ (hx') n _).mpr
  intro l hl
  rw [f.map_dividedCoordinates h d b c hP hQ hR hS hx,
    (b.mem_dividedImage_iff_coordinates hR hP hx n z).mp hz l hl, map_zero]

theorem map_dividedImage_mem_iff (hi : Function.Injective (τ)) (n : ℕ) (z : L) :
    F z ∈ (ε).dividedImage n ↔ z ∈ (δ).dividedImage n := by
  rw [c.mem_dividedImage_iff_coordinates hS hQ (hx') n,
    b.mem_dividedImage_iff_coordinates hR hP hx n]
  refine forall_congr' (fun l ↦ forall_congr' fun _ ↦ ?_)
  rw [f.map_dividedCoordinates h d b c hP hQ hR hS hx, ← map_zero (τ), hi.eq_iff]

theorem mapCoordinateReduction_injective (hi : Function.Injective (τ)) :
    Function.Injective (F) := by
  let := (b.completedEval hP).toAlgebra
  intro z w he
  apply (E).injective
  refine Subtype.ext (funext fun l ↦ hi ?_)
  rw [← f.map_dividedCoordinates h d b c hP hQ hR hS hx, he,
    f.map_dividedCoordinates h d b c hP hQ hR hS hx]

end TauCeti.Prism.Hom
