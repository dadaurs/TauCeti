/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCoordinateDiagonal

-- Evaluate the residue algebra and the exponent of the original variable.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights
import all TauCeti.RingTheory.Prismatic.NygaardRootExponents

/-!
# The quantum monomial basis criterion

The inputs concern the residue module and the integral monomial
relations. The comparison with another filtration uses only the initial
step and cyclic divided powers in the successive quotients. In particular,
the hypotheses contain no Nygaard comparisons or Frobenius formula on
the basis.
-/

public noncomputable section

open Ideal
open scoped Pointwise

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation) [Algebra R A]
  (q : R) (Y : Perfection A p) (u : exponents p → A)

local notation "φ" => DeltaRing.frobenius p R
local notation "ψ" => DeltaRing.frobenius p A
local notation "δ" => d.map f
local notation "K" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "V" => twist ψ (A ⧸ span (singleton (Orientation.gen δ)))
local notation "π" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))

attribute [local instance] weightResidueAlgebra

/-- The raw monomial data in the one-coordinate prismatic envelope. -/
structure QuantumBasis : Prop where
  base : f.toRingHom = algebraMap R A
  parameter : φ q = q ^ p
  orientation : d.gen = QCrys.qInteger q p
  monomial : ∀ i, qFactorial (f q) (weight i) * u i = value Y i
  independent : LinearIndependent (R ⧸ K) (fun i ↦ Ideal.Quotient.mk J (u i))
  generate : Submodule.span (R ⧸ K) (Set.range (fun i ↦ Ideal.Quotient.mk J (u i))) = ⊤

namespace QuantumBasis

variable {f d q Y u} (b : f.QuantumBasis d q Y u)
  (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

include b ht hR in
theorem diagonal : ∃ e c, f.DiagonalBasis d e weight u (scale p) c := by
  obtain ⟨e, he⟩ := hR.bijective.surjective d.gen
  exact ⟨e, f.exists_coordinate_diagonal d ht b.parameter b.orientation Y b.monomial
    b.base he b.independent b.generate⟩

include b ht in
/-- The integral element `Y^p / d` exists and is unique. -/
theorem existsUnique_divided_variable : ∃! x : A, Y.val 0 ^ p = (δ).gen * x := by
  have hw : weight (fraction p 0 1) = 1 := by
    change ⌊((1 : ℕ) / (p : ℚ) ^ 0)⌋₊ = 1
    simp
  have hu := b.monomial (fraction p 0 1)
  rw [hw, qFactorial_one, one_mul, value_fraction, pow_one] at hu
  obtain ⟨c, hc⟩ :=
    f.frobenius_coordinate d ht b.parameter b.orientation Y b.monomial (fraction p 0 1)
  rw [hu, hw, pow_one, frobenius_roots ht Y] at hc
  exact ⟨_, hc, fun y hy ↦ (δ).isRegular.left (hy.symm.trans hc)⟩

include b ht hR in
theorem image (n : ℕ) :
    (δ).dividedImage n = ⨅ m : ℕ, cutoff ψ (δ).gen u n ⊔ (p : A) ^ m • (⊤ : Submodule A V) := by
  obtain ⟨_, _, hd⟩ := b.diagonal hR ht
  exact hd.coordinate_image hR ht n

include b ht hR in
/-- Recognize the conjugate steps from the degree-zero image and the
divided-power calculation on the associated graded module. -/
theorem good {x : A} (hx : Y.val 0 ^ p = (δ).gen * x)
    (W : ℕ → Submodule A V) (hzero : W 0 = Submodule.span A {(show V from π 1)})
    (g : ℕ → V) (hgen : ∀ n, W (n + 1) = W n ⊔ Submodule.span A {g n})
    (hpow : ∀ n, ((n + 1).factorial : A) • g n - (show V from π (x ^ (n + 1))) ∈ W n) :
    GoodForSteps (δ).isRegular (fil ψ Q.ideal) W := by
  obtain ⟨_, _, hd⟩ := b.diagonal hR ht
  have hq : ψ (f q) = f q ^ p := by rw [← f.map_frobenius, b.parameter, map_pow]
  have he : (δ).gen = QCrys.qInteger (f q) p := by
    change f d.gen = _
    rw [b.orientation, QCrys.map_qInteger]
  exact hd.coordinate_good hR ht Y hq he b.monomial ((frobenius_roots ht Y 0).trans hx)
    W hzero g hgen hpow

end QuantumBasis

end TauCeti.Prism.Hom
