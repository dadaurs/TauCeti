/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturatedSpan
public import TauCeti.RingTheory.Prismatic.NygaardDiagonalSteps

/-!
# Comparing a conjugate filtration using its graded divided powers

For a coordinate presentation, suppose the ordinary powers of a
degree-one class generate the successive conjugate grades after
inverting the residue characteristic. A factorial relation in the
coordinate ring suffices to identify the whole filtration with the
divided images. The two inclusions use saturation of different
quotients. This criterion requires no equality of steps as input.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {A : Type*} [CommRing A] {ψ : A →+* A} {d : A} (hd : IsRegular d)
  {y x : A} (hy : ψ y = d * x)

local notation "V" => twist ψ (A ⧸ span (singleton d))
local notation "q" => Ideal.Quotient.mk (span (singleton d))

include hy in
theorem power_mem_dividedImage (n : ℕ) :
    q (x ^ n) ∈ (gradeToTwist ψ hd n).hom.range := by
  have he : ψ (y ^ n) = d ^ n * x ^ n := by rw [map_pow, hy, mul_pow]
  let z : fil ψ (span {d}) n := ⟨y ^ n, mem_fil_span_singleton_iff.mpr ⟨_, he⟩⟩
  refine ⟨Submodule.Quotient.mk z, ?_⟩
  change grDividedFrobenius ψ hd n (Submodule.Quotient.mk z) = _
  rw [grDividedFrobenius_mk, (dividedFrobenius_eq_iff hd).mpr
    (show d ^ n * x ^ n = ψ z from he.symm)]
  rfl

include hd hy in
/-- Clear a factorial in a weighted coordinate before reducing by the orientation. -/
theorem power_divided_relation {n : ℕ} {u U r z : A} (hu : d ^ n * U = ψ u)
    (hr : r * u = z * y ^ n) (hf : q (ψ r) = q (n.factorial : A)) :
    (n.factorial : A) • (show V from q U) = z • (show V from q (x ^ n)) := by
  have he : ψ r * U = ψ z * x ^ n := by
    apply (hd.pow n).left
    change d ^ n * (ψ r * U) = d ^ n * (ψ z * x ^ n)
    have he := congrArg ψ hr
    rw [map_mul, map_mul, map_pow, hy, mul_pow, ← hu] at he
    rwa [mul_left_comm, mul_left_comm _ (ψ z)]
  change q (ψ (n.factorial : A)) * q U = q (ψ z) * q (x ^ n)
  rw [map_natCast ψ, ← hf, ← map_mul, he, map_mul]

end TauCeti.Prismatic.Nygaard

universe v

namespace TauCeti.Prism.Hom.WeightPresentation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type v} {ι : Type*} [CommRing R] [CommRing A]
  [Algebra R A] [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} {e : R} {w : ι → ℕ} {u U : ι → A}
  (b : f.WeightPresentation d e w u U)
  (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "ψ" => DeltaRing.frobenius p A
local notation "δ" => d.map f
local notation "V" => twist ψ (A ⧸ span (singleton (Orientation.gen δ)))
local notation "q" => Ideal.Quotient.mk (span (singleton (Orientation.gen δ)))

include b hR ht in
/-- The conjugate input consists of generation on successive grades,
closedness and saturation. The output identifies the steps themselves. -/
theorem good_of_powers (W : ℕ → Submodule A V) (hm : Monotone W)
    (hc : ∀ n, (⨅ m : ℕ, W n ⊔ (p : A) ^ m • (⊤ : Submodule A V)) ≤ W n)
    (hs : ∀ n, IsSMulRegular (V ⧸ W n) (p : A))
    {x y : A} (hy : ψ y = (δ).gen * x)
    (hg : GeneratesAfterInverting W (fun n ↦ q (x ^ n)))
    (hfac : ∀ a, ∃ r z : A, r * u a = z * y ^ w a ∧
      q (ψ r) = q ((w a).factorial : A)) :
    GoodForSteps (δ).isRegular (fil ψ Q.ideal) W := by
  have hgood := goodForSteps_iff.mp (b.good hR ht)
  have hd : (δ).dividedImage = closedWeightedStep (δ) w U := funext hgood.2
  refine goodForSteps_iff.mpr ⟨hgood.1, fun n ↦ le_antisymm ?_ ?_⟩
  · rw [hgood.2 n]
    refine le_trans (iInf_mono fun m ↦ sup_le_sup ?_ le_rfl) (hc n)
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨r, z, hr, hf⟩ := hfac a
    apply mem_of_natCast_smul_mem Q.natCast_mem_jacobson _ (hs n) (Nat.factorial_ne_zero (w a))
    rw [power_divided_relation (δ).isRegular hy (b.diagonal a) hr hf]
    exact (W n).smul_mem _ ((hm a.property) (hg.mem _))
  · have hh : Monotone (δ).dividedImage := by rw [hd]; exact closedWeightedStep_mono _ _ _
    exact hg.le Q.natCast_mem_jacobson hh (b.regular_cokernel hR d ht)
      (power_mem_dividedImage (δ).isRegular hy) n

end TauCeti.Prism.Hom.WeightPresentation
