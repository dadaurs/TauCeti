/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Associated
public import TauCeti.RingTheory.Prismatic.Gauge.GlueLine
public import Mathlib.RingTheory.WittVector.Complete

/-!
# The associated graded of a gauge line

A shifted line has a copy of the residue module in every index at least s,
linked by the identity, and vanishes below s. Over perfect Witt vectors the
identification is given by the zeroth Witt coordinate.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

variable {W : Type*} [CommRing W] {p : ℕ}

/-- The action of u on associated graded pieces. -/
def Diagram.pieceUp (D : Diagram W p) (i : ℤ) : D.Piece i →ₗ[W] D.Piece (i + 1) :=
  Submodule.liftQ _ ((D.symbol (i + 1)).comp (D.u i)) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, D.ut, map_nsmul, D.piece_annihilated])

theorem Diagram.pieceUp_symbol (D : Diagram W p) (i : ℤ) (x : D.M i) :
    D.pieceUp i (D.symbol i x) = D.symbol (i + 1) (D.u i x) := by rfl

namespace line

variable (W p) {s i : ℤ}

theorem piece_subsingleton (hi : i < s) : Subsingleton ((line W p s).Piece i) := by
  have hz : ∀ x : (line W p s).Piece i, x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have he := (line W p s).symbol_t i y
    rw [t_apply, ite_eq_left hi] at he
    exact he
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

theorem range_t (hi : s ≤ i) :
    LinearMap.range ((line W p s).t i) = Ideal.span {(p : W)} := by
  ext x
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [t_apply, ite_eq_right hi.not_gt, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [t_apply, ite_eq_right hi.not_gt, nsmul_eq_mul]⟩

/-- A nonvanishing piece has the canonical residue-module coordinates. -/
def pieceEquiv (hi : s ≤ i) : (line W p s).Piece i ≃ₗ[W] W ⧸ Ideal.span {(p : W)} :=
  Submodule.quotEquivOfEq _ _ (range_t W p hi)

theorem pieceEquiv_symbol (hi : s ≤ i) (x : W) :
    pieceEquiv W p hi ((line W p s).symbol i x) =
      Ideal.Quotient.mk (Ideal.span {(p : W)}) x := by rfl

theorem pieceEquiv_up (hi : s ≤ i) (x : (line W p s).Piece i) :
    pieceEquiv W p (show s ≤ i + 1 by omega) ((line W p s).pieceUp i x) =
      pieceEquiv W p hi x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change pieceEquiv W p _ ((line W p s).symbol (i + 1) ((line W p s).u i y)) = _
  rw [u_apply, ite_eq_right hi.not_gt]
  rfl

variable [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- The associated graded in each index above the jump, including the jump. -/
def wittPieceEquiv (hi : s ≤ i) : (line (WittVector p k) p s).Piece i ≃+ k :=
  (pieceEquiv (WittVector p k) p hi).toAddEquiv.trans WittVector.quotientPEquiv.toAddEquiv

theorem wittPieceEquiv_symbol (hi : s ≤ i) (x : WittVector p k) :
    wittPieceEquiv p k hi ((line (WittVector p k) p s).symbol i x) = x.coeff 0 := by rfl

end line

end TauCeti.Prismatic.Gauge
