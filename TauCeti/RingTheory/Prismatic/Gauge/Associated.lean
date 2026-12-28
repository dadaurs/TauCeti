/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Total
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Associated grading as the ordinary fibre at t = 0

This computes the cokernel of t even when t is not injective. A derived
specialization would in general retain the kernel in a second degree.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type*} [CommRing W] {p : ℕ} (D : Diagram W p)

/-- The ordinary associated graded piece at filtration index i. -/
abbrev Piece (i : ℤ) := D.M i ⧸ LinearMap.range (D.t i)

/-- The quotient map to a graded piece. -/
abbrev symbol (i : ℤ) := (LinearMap.range (D.t i)).mkQ

theorem symbol_t (i : ℤ) (x : D.M (i + 1)) : D.symbol i (D.t i x) = 0 := by
  rw [symbol, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨x, rfl⟩

theorem piece_annihilated (i : ℤ) (x : D.Piece i) : p • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change p • D.symbol i y = 0
  rw [← map_nsmul, ← D.tu, symbol_t]

/-- The underlying module of the fibre over t = 0. -/
abbrev TZero := D.Total ⧸ LinearMap.range D.down

/-- The specialization to t = 0. -/
abbrev modT := (LinearMap.range D.down).mkQ

/-- The sum of the componentwise symbol maps. -/
def symbols : D.Total →ₗ[W] ⨁ i, D.Piece i :=
  DirectSum.toModule W ℤ _ fun i ↦ (DirectSum.lof W ℤ D.Piece i).comp (D.symbol i)

theorem symbols_incl (i : ℤ) (x : D.M i) :
    D.symbols (D.incl i x) = DirectSum.lof W ℤ D.Piece i (D.symbol i x) := by
  rw [symbols, incl, toModule_lof]
  rfl

theorem symbols_down : D.symbols.comp D.down = 0 := by
  apply D.total_ext
  intro i
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
  intro x
  rw [LinearMap.comp_apply, down_incl, symbols_incl, symbol_t, map_zero, LinearMap.zero_apply]

/-- The induced symbol map on the fibre. -/
def toPieces : D.TZero →ₗ[W] ⨁ i, D.Piece i :=
  Submodule.liftQ _ D.symbols (by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun D.symbols_down x)

/-- Include an associated graded piece into the ordinary fibre. -/
def ofPiece (i : ℤ) : D.Piece i →ₗ[W] D.TZero :=
  Submodule.liftQ _ (D.modT.comp (D.incl i)) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← down_incl, modT, ← LinearMap.mem_ker,
      Submodule.ker_mkQ]
    exact ⟨_, rfl⟩)

/-- Assemble the inclusions of all the graded pieces. -/
def ofPieces : (⨁ i, D.Piece i) →ₗ[W] D.TZero :=
  DirectSum.toModule W ℤ _ D.ofPiece

theorem ofPieces_symbol (i : ℤ) (x : D.M i) :
    D.ofPieces (DirectSum.lof W ℤ D.Piece i (D.symbol i x)) = D.modT (D.incl i x) := by
  rw [ofPieces, toModule_lof]
  rfl

theorem toPieces_modT (i : ℤ) (x : D.M i) :
    D.toPieces (D.modT (D.incl i x)) = DirectSum.lof W ℤ D.Piece i (D.symbol i x) :=
  D.symbols_incl i x

/-- The ordinary t = 0 specialization is the sum of the associated graded pieces. -/
def tZeroEquiv : D.TZero ≃ₗ[W] ⨁ i, D.Piece i :=
  LinearEquiv.ofLinearMap D.toPieces D.ofPieces (by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change D.toPieces (D.ofPieces (DirectSum.lof W ℤ D.Piece i (D.symbol i x))) = _
    rw [ofPieces_symbol, toPieces_modT]
    rfl) (by
    have he : D.ofPieces.comp D.symbols = D.modT := by
      apply D.total_ext
      intro i x
      rw [LinearMap.comp_apply, symbols_incl, ofPieces_symbol]
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact DFunLike.congr_fun he x)

end TauCeti.Prismatic.Gauge.Diagram
