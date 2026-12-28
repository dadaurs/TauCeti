/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletion
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionCoordinates
public import TauCeti.RingTheory.Prismatic.NygaardDividedSpanGrade
import TauCeti.RingTheory.AdicCompletion.Basic

-- Reinterpret the same submodule through the shifted scalar action.
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateScalars
import all TauCeti.RingTheory.Prismatic.NygaardQuantumSpan
import all TauCeti.RingTheory.Prismatic.NygaardDividedSpan
import all TauCeti.RingTheory.Prismatic.NygaardDividedSpanGrade

/-!
# Divided-Frobenius images in the completed divided-power basis

Over the completed coordinate quotient the image in degree `n` has
basis the divided powers of orders zero through `n`. Its successive
quotient by the previous image has one generator. The full image,
rather than that quotient, is the step compared to the Nygaard grade.
-/

public noncomputable section

open Ideal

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
local notation "X" => span (singleton (variableOne p K))
local notation "B" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)

variable {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)

local notation "𝒢" => b.dividedPower ht hx

local notation "H" => span (singleton (p : B))
local notation "ψ" => DeltaRing.frobenius p A

/-- Restricted divided-power coordinates in the reduction. -/
def dividedCoordinates :
    letI := (b.completedEval ht).toAlgebra
    L ≃ₗ[B] (H).restrictedFamilies ℕ :=
  letI := (b.completedEval ht).toAlgebra
  letI := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  familyCoordinates (g := 𝒢) p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx)

local notation "E" => b.dividedCoordinates hR ht hx

theorem dividedCoordinates_apply (j i : ℕ) :
    (E (𝒢 j) : ℕ → B) i = if i = j then 1 else 0 := by
  let := (b.completedEval ht).toAlgebra
  let := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  exact familyCoordinates_basis (g := 𝒢) p (regular_reduction ht (δ))
    (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx) j i

/-- The divided-Frobenius image with scalars in the completed quotient. -/
def dividedImageOver (n : ℕ) :
    letI := (b.completedEval ht).toAlgebra
    Submodule B L :=
  letI := (b.completedEval ht).toAlgebra
  (coordinateScalars (S := B) (φ := ψ) (d := (δ).gen)
    (b.completedEval_range hR ht)).symm ((δ).dividedImage n)

local notation "W" => b.dividedImageOver hR ht

theorem dividedImageOver_mem (n : ℕ) (z : L) :
    z ∈ W n ↔ z ∈ (δ).dividedImage n := Iff.rfl

theorem dividedImageOver_eq (n : ℕ) :
    letI := (b.completedEval ht).toAlgebra
    W n = dividedSpan B 𝒢 n := by
  let := (b.completedEval ht).toAlgebra
  rw [dividedImageOver, b.dividedImage_eq_coordinateStep hR ht hx]
  rfl

theorem mem_dividedImage_iff_coordinates (n : ℕ) (z : L) :
    z ∈ (δ).dividedImage n ↔ ∀ i > n, (E z : ℕ → B) i = 0 := by
  let := (b.completedEval ht).toAlgebra
  let := (IsAdicComplete.span_natCast_iff (R := B) (S := L) p).mpr (complete_reduction ht (δ))
  rw [← b.dividedImageOver_mem hR ht, b.dividedImageOver_eq hR ht hx]
  simpa only [Set.mem_Iic, not_le, dividedSpan, dividedCoordinates] using
    mem_span_image_iff_familyCoordinates (g := 𝒢) p (regular_reduction ht (δ))
      (b.dividedPower_coefficients hR ht hx) (b.dividedPower_span_mod hR ht hx)
      (Set.finite_Iic n) z

/-- The `n+1` divided-power generators as a basis of the image. -/
def dividedImageBasis (n : ℕ) :
    letI := (b.completedEval ht).toAlgebra
    Module.Basis (Set.Iic n) B (W n) :=
  letI := (b.completedEval ht).toAlgebra
  (dividedSpanBasis (b.dividedPower_independent hR ht hx) n).map
    (LinearEquiv.ofEq _ _ (b.dividedImageOver_eq hR ht hx n).symm)

theorem dividedImageBasis_apply (n : ℕ) (i : Set.Iic n) :
    (b.dividedImageBasis hR ht hx n i : L) = 𝒢 i := by
  let := (b.completedEval ht).toAlgebra
  rw [dividedImageBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    dividedSpanBasis_apply]

/-- Rank one for each successive quotient in the increasing image filtration. -/
def dividedImageGradeEquiv (n : ℕ) :
    letI := (b.completedEval ht).toAlgebra
    B ≃ₗ[B] (W (n + 1) ⧸ (W n).comap (W (n + 1)).subtype) := by
  let := (b.completedEval ht).toAlgebra
  rw [b.dividedImageOver_eq hR ht hx, b.dividedImageOver_eq hR ht hx]
  exact dividedSpanGradeEquiv (b.dividedPower_independent hR ht hx) n

end TauCeti.Prism.Hom.QuantumBasis
