/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardClosedRecognition
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Passage from finite divided images to the actual graded image

The transverse kernel bound lets one correct approximate preimages by
elements of the next step. Compatible lifts then converge in the ambient
ring. This proves closedness of the graded image and computes it from
finite images of the dense ideals in the setting of Proposition 12.8.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard

variable {D : Type*} [CommRing D] {θ : D →+* D} {r d : D} (hd : IsRegular d)
  (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ fil θ (span {d}) i)
  (hK : ModKernel θ r hd M hM) (ha : Antitone M)

local notation "I" => (span (singleton r) ⊔ span (singleton d))
local notation "J" n:max => (span (singleton r) ^ n ⊔ span (singleton d))
local notation "N" i:max => fil θ (span (singleton d)) i
local notation "F" => dividedFrobenius θ hd

include hr ht hK ha in
private theorem compatible_approximations (i : ℕ) (w : D)
    (hw : ∀ n : ℕ, ∃ x : N i, x.val ∈ M i ∧ F i x - w ∈ J n) :
    ∃ u : ℕ → N i, (∀ n, F i (u n) - w ∈ J n) ∧
      ∀ n, r ^ n ∣ (u (n + 1)).val - (u n).val := by
  let P (n : ℕ) := {x : N i // x.val ∈ M i ∧ F i x - w ∈ J n}
  have step (n : ℕ) (x : P n) : ∃ y : P (n + 1), r ^ n ∣ y.val.val - x.val.val := by
    obtain ⟨v, hv, he⟩ := hw (n + 1)
    have hle : J(n + 1) ≤ J n := sup_le_sup_right
      (Ideal.pow_le_pow_right n.le_succ) _
    have he' := (J n).sub_mem (hle he) x.property.2
    rw [sub_sub_sub_cancel_right, ← map_sub] at he'
    have hm := (M i).sub_mem hv x.property.1
    obtain ⟨a, ha', b, _, hb⟩ := ModKernel.lift hd hr ht M hM hK i n ⟨_, hm⟩ he'
    let z : N i := ⟨a, hM i (ha i.le_succ ha')⟩
    have hz : F i z ∈ J(n + 1) :=
      Submodule.mem_sup_right ((dividedFrobenius_mem_span_singleton_iff hd z).mpr (hM _ ha'))
    refine ⟨⟨v - z, (M i).sub_mem hv (ha i.le_succ ha'), ?_⟩, b, ?_⟩
    · rw [map_sub, sub_right_comm]
      exact (J(n + 1)).sub_mem he hz
    · change v.val - a - x.val.val = _
      change v.val - x.val.val = _ at hb
      rw [sub_right_comm, hb, add_sub_cancel_left]
  choose advance hn using step
  obtain ⟨x, hx⟩ := hw 0
  let u (n : ℕ) : P n := Nat.rec (motive := P) ⟨x, hx⟩ advance n
  exact ⟨fun n ↦ (u n).val, fun n ↦ (u n).property.2, fun n ↦ hn n (u n)⟩

variable (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ)
  (hD : IsDerivedComplete (span {r}) D)

include hd ht hD in
theorem iInf_pow_sup_span : (⨅ n : ℕ, J n) = span {d} := by
  refine le_antisymm (fun x hx ↦ ?_) (le_iInf fun _ ↦ le_sup_right)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hs := isHausdorff_thickening hd (dvd_pow_mul_of_transverse ht) hD 1
  rw [pow_one] at hs
  apply hs.haus
  intro n
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (((Submodule.mem_iInf _).mp hx) n)
  rw [← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero, SModEq.zero]
  simpa using (Submodule.mem_sup_left hy : y ∈ J n)

include hr ht hK ha hθ hD in
/-- Compatible approximations by dense divided values give an actual
graded preimage. No assumption of closedness of the image is needed. -/
theorem ModKernel.mem_range_of_approx (i : ℕ) (w : D)
    (hw : ∀ n : ℕ, ∃ x : N i, x.val ∈ M i ∧ F i x - w ∈ J n) :
    Ideal.Quotient.mk (span {d}) w ∈ Set.range (grDividedFrobenius θ hd i) := by
  obtain ⟨u, hu, hv⟩ := compatible_approximations hd hr ht M hM hK ha i w hw
  have := hD.isPrecomplete (Submodule.fg_span_singleton r)
  obtain ⟨x, hx⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    («I» := span {r}) (u := fun n ↦ (u n).val) fun n ↦
      (Ideal.mem_span_singleton_pow_smul_top_iff r _ n).mpr (hv n)
  have h (n : ℕ) : x - (u n).val ∈ I ^ n := by
    rw [← neg_sub]
    apply (I ^ n).neg_mem
    apply Ideal.pow_right_mono (show span {r} ≤ I from le_sup_left)
    rw [span_singleton_pow, mem_span_singleton]
    exact (Ideal.mem_span_singleton_pow_smul_top_iff r _ n).mp (hx n)
  have hx' : x ∈ N i := by
    rw [← iInf_fil_sup_pow hd (dvd_pow_mul_of_transverse ht) hθ hD i, Submodule.mem_iInf]
    exact fun n ↦ Submodule.mem_sup.mpr ⟨_, (u n).property, _, h n, add_sub_cancel _ _⟩
  let v : N i := ⟨x, hx'⟩
  refine ⟨Submodule.Quotient.mk v, ?_⟩
  rw [grDividedFrobenius_mk]
  apply Ideal.Quotient.eq.mpr
  apply (iInf_pow_sup_span hd ht hD).le
  rw [Submodule.mem_iInf]
  intro n
  let m := n + 0 * i + (i + 1)
  have he := dividedFrobenius_sub_mem_sup hd (dvd_pow_mul_of_transverse ht) hθ
    i n 1 v (u m) (h m)
  rw [pow_one] at he
  have hle : J m ≤ J n := sup_le_sup_right
    (Ideal.pow_le_pow_right (by dsimp [m]; omega)) _
  have hadd := (J n).add_mem he (hle (hu m))
  rwa [sub_add_sub_cancel] at hadd

include hr ht hK ha hθ hD in
/-- Compute the image from all finite reductions of the dense steps. -/
theorem ModKernel.mem_range_iff (hzero : M 0 = ⊤) (i : ℕ) (w : D) :
    Ideal.Quotient.mk (span {d}) w ∈ Set.range (grDividedFrobenius θ hd i) ↔
      ∀ n : ℕ, ∃ x : N i, x.val ∈ M i ∧ F i x - w ∈ J n := by
  refine ⟨?_, ModKernel.mem_range_of_approx hd hr ht M hM hK ha hθ hD i w⟩
  rintro ⟨v, hv⟩ n
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    rw [grDividedFrobenius_mk] at hv
    have hx : F i x - w ∈ span {d} := Ideal.Quotient.eq.mp hv
    have he := congrFun (ModKernel.closure_eq_fil hd hr ht M hM hK hθ hD hzero) i
    have hm : x.val ∈ ⨅ s : ℕ, M i ⊔ I ^ s := he.symm ▸ x.property
    obtain ⟨y, hy, z, hz, he'⟩ := Submodule.mem_sup.mp
      (((Submodule.mem_iInf _).mp hm) (n + 0 * i + (i + 1)))
    let u : N i := ⟨y, hM i hy⟩
    refine ⟨u, hy, ?_⟩
    have hv' := dividedFrobenius_sub_mem_sup hd (dvd_pow_mul_of_transverse ht) hθ i n 1 x u
      (by change x.val - y ∈ _; rw [← he', add_sub_cancel_left]; exact hz)
    rw [pow_one] at hv'
    have hsub := (J n).sub_mem (Submodule.mem_sup_right hx) hv'
    rwa [sub_sub_sub_cancel_left] at hsub

include hr ht hK ha hθ hD in
/-- Membership can be tested at every finite precision, without first
choosing compatible preimages of the finite classes. -/
theorem ModKernel.mem_range_iff_reduceMod (hzero : M 0 = ⊤) (i : ℕ)
    (w : D ⧸ span {d}) :
    w ∈ Set.range (grDividedFrobenius θ hd i) ↔
      ∀ n, reduceMod r d n w ∈
        Set.range (fun x ↦ reduceMod r d n (grDividedFrobenius θ hd i x)) := by
  constructor
  · rintro ⟨v, rfl⟩ n
    exact ⟨v, rfl⟩
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    intro hw
    apply (ModKernel.mem_range_iff hd hr ht M hM hK ha hθ hD hzero i w).mpr
    intro n
    obtain ⟨z, hz⟩ := hw n
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      have he : Ideal.Quotient.mk (span {d}) (F i z) ∈
          Set.range (grDividedFrobenius θ hd i) :=
        ⟨Submodule.Quotient.mk z, grDividedFrobenius_mk θ hd z⟩
      obtain ⟨x, hx, hu⟩ := (ModKernel.mem_range_iff hd hr ht M hM hK ha hθ hD hzero i
        (F i z)).mp he n
      have hz' : F i z - w ∈ J n := Ideal.Quotient.eq.mp
        ((congrArg (reduceMod r d n) (grDividedFrobenius_mk θ hd z).symm).trans hz)
      refine ⟨x, hx, ?_⟩
      have hadd := (J n).add_mem hu hz'
      rwa [sub_add_sub_cancel] at hadd


variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (g : A ⊗[R] B →+* D) {φ : A →+* A} {ψ : B →+* B} {a : A} {b : B}
  (hg : ∀ x y, θ (g (x ⊗ₜ[R] y)) = g (φ x ⊗ₜ[R] ψ y))
  (ha : g (a ⊗ₜ[R] (1 : B)) = d) (hb : g ((1 : A) ⊗ₜ[R] b) = d)
  (hker : ModKernel θ r hd (fun i ↦ ((convolution R φ ψ a b).ideal i).map g)
    (map_convolution_le_fil g hg ha hb))

include hr ht hθ hD hker in
/-- The actual graded image is the intersection of the inverse images of
the finite twisted spans of pure divided tensors. -/
theorem mem_range_grDivided_iff_reducedGenerators (hA : IsRegular a) (hB : IsRegular b)
    (i : ℕ) (w : D ⧸ span {d}) :
    w ∈ Set.range (grDividedFrobenius θ hd i) ↔
      ∀ n, reduceMod r d n w ∈ (Submodule.span D (reducedGenerators g θ r d φ ψ hA hB i n) :
        Set (twist θ (D ⧸ J n))) := by
  have hn : Antitone (fun i ↦ ((convolution R φ ψ a b).ideal i).map g) :=
    fun _ _ hij ↦ Ideal.map_mono ((convolution R φ ψ a b).antitone hij)
  rw [ModKernel.mem_range_iff_reduceMod hd hr ht _ _ hker hn hθ hD
    (by simp [Ideal.map_top])]
  exact forall_congr' fun n ↦ by
    rw [range_reduceMod_grDivided_of_modKernel hd hr ht hθ hD g hg ha hb hker hA hB]
    rfl

end TauCeti.Prismatic.Nygaard
