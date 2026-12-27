/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardPowerComparison
import TauCeti.RingTheory.Prismatic.NygaardSaturatedDensity

/-!
# Recognizing the steps from the graded divided-power law

When an integral divided-power generator is available in each grade,
the comparison requires saturation only on the Nygaard side. Cancel the
factorial modulo the preceding divided image, already identified by
induction. Derived completeness then upgrades generation on the special
fibre. Closedness and saturation of the conjugate steps follow.
-/

public noncomputable section

open Ideal
open scoped Pointwise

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
/-- Compare with increasing steps whose successive quotients are
cyclic on the divided powers of a degree-one element. -/
theorem good_of_divided_powers (W : ℕ → Submodule A V)
    {x y : A} (hy : ψ y = (δ).gen * x)
    (hzero : W 0 = Submodule.span A {(show V from q 1)})
    (g : ℕ → V) (hgen : ∀ n, W (n + 1) = W n ⊔ Submodule.span A {g n})
    (hpow : ∀ n, ((n + 1).factorial : A) • g n - (show V from q (x ^ (n + 1))) ∈ W n)
    (hfac : ∀ a, ∃ r z : A, r * u a = z * y ^ w a ∧
      q (ψ r) = q ((w a).factorial : A)) :
    GoodForSteps (δ).isRegular (fil ψ Q.ideal) W := by
  have hm : Monotone W := monotone_nat_of_le_succ fun n ↦ by rw [hgen]; exact le_sup_left
  have hfg (n : ℕ) : (W n).FG := by
    induction n with
    | zero => rw [hzero]; exact Submodule.fg_span_singleton _
    | succ n ih => rw [hgen]; exact ih.sup (Submodule.fg_span_singleton _)
  have hgood := goodForSteps_iff.mp (b.good hR ht)
  have hd : (δ).dividedImage = closedWeightedStep (δ) w U := funext hgood.2
  have hmono : Monotone (δ).dividedImage := by rw [hd]; exact closedWeightedStep_mono _ _ _
  have hreg := b.regular_cokernel hR d ht
  have hg (n : ℕ) : g n ∈ W (n + 1) := by
    rw [hgen]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have recover {n : ℕ} {a b : V} (ha : a ∈ W n) (hab : a - b ∈ W n) : b ∈ W n := by
    have h := (W n).sub_mem ha hab
    rwa [sub_sub_cancel] at h
  have hx (n : ℕ) : (show V from q (x ^ n)) ∈ W n := by
    cases n with
    | zero =>
      rw [pow_zero, hzero]
      exact Submodule.mem_span_singleton_self (show V from q 1)
    | succ n =>
      have hl := (W (n + 1)).smul_mem ((n + 1).factorial : A) (hg n)
      exact recover hl (hm n.le_succ (hpow n))
  have hG : GeneratesAfterInverting W (fun n ↦ q (x ^ n)) :=
    .of_divided hx (by rw [pow_zero, hzero]) g (fun n ↦ (hgen n).le) hpow
  have hl := hG.le Q.natCast_mem_jacobson hmono hreg (power_mem_dividedImage (δ).isRegular hy)
  have cover (n : ℕ) (h : weightSpan ψ (δ).gen w U n ≤ W n) :
      (δ).dividedImage n ≤ W n := by
    refine le_of_dense_of_fg (r := (p : A)) (mem_sup_left (mem_span_singleton_self _))
      Q.isDerivedComplete (isDerivedComplete_twist_quotient Q.isDerivedComplete
        Q.le_comap_frobenius (δ).gen) (hfg n) (hreg n) (hl n) ?_
    rw [hd, closedWeightedStep]
    exact iInf_le_of_le 1 (by rw [pow_one]; exact sup_le_sup h le_rfl)
  have hU (a : ι) : (show V from q (U a)) ∈ (δ).dividedImage (w a) := by
    rw [hd, closedWeightedStep, Submodule.mem_iInf]
    exact fun _ ↦ Submodule.mem_sup_left (Submodule.subset_span ⟨⟨a, le_rfl⟩, rfl⟩)
  refine goodForSteps_iff.mpr ⟨hgood.1, fun n ↦ le_antisymm ?_ (hl n)⟩
  change (δ).dividedImage n ≤ W n
  induction n with
  | zero =>
    apply cover
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨r, z, hr, hf⟩ := hfac a
    have he := power_divided_relation (δ).isRegular hy (b.diagonal a) hr hf
    rw [Nat.eq_zero_of_le_zero ha, Nat.factorial_zero, Nat.cast_one, one_smul] at he
    change (show V from q (U a)) ∈ W 0
    rw [he]
    exact (W 0).smul_mem _ (hx 0)
  | succ n ih =>
    apply cover
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    rcases Nat.eq_or_lt_of_le ha with he | he
    · obtain ⟨r, z, hr, hf⟩ := hfac a
      have heq := power_divided_relation (δ).isRegular hy (b.diagonal a) hr hf
      rw [he] at heq
      have hm' : z • g n - (show V from q (U a)) ∈ (δ).dividedImage n := by
        apply mem_of_natCast_smul_mem Q.natCast_mem_jacobson _ (hreg n)
          (Nat.factorial_ne_zero (n + 1))
        rw [smul_sub, heq, smul_comm _ z, ← smul_sub]
        exact hl n ((W n).smul_mem _ (hpow n))
      exact recover ((W (n + 1)).smul_mem z (hg n)) (hm n.le_succ (ih hm'))
    · exact hm n.le_succ (ih (hmono (Nat.le_of_lt_succ he) (hU a)))

end TauCeti.Prism.Hom.WeightPresentation
