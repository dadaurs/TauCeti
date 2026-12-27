/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardClosedConvolution

/-!
# A mod-`r` criterion for recognizing a closed filtration

For the convolution argument in Bhatt–Scholze, Proposition 12.8, assume
`r` is regular modulo the orientation and is fixed by Frobenius. A kernel
calculation modulo `(r,d)` on a dense family of ideals implies injectivity
of divided Frobenius on the closed grades. This gives a criterion for
identifying the closed convolution with Nygaard in the transversal case.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard

variable {D : Type*} [CommRing D] {θ : D →+* D} {r d : D} (hd : IsRegular d)
  (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ fil θ (span {d}) i)

local notation "I" => (span (singleton r) ⊔ span (singleton d))
local notation "J" n:max => (span (singleton r) ^ n ⊔ span (singleton d))
local notation "L" i:max => (⨅ n : ℕ, M i ⊔ I ^ n)

include ht in
/-- A transverse pair has torsion bound zero. -/
theorem dvd_pow_mul_of_transverse (m : ℕ) (x : D) (hx : d ∣ r ^ m * x) :
    d ∣ r ^ 0 * x := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [pow_succ', mul_assoc] at hx
    exact ih (ht _ hx)

include ht in
private theorem cancel_mem_sup_pow (n : ℕ) (x : D) (h : r * x ∈ J(n + 1)) :
    x ∈ J n := by
  rw [span_singleton_pow, Submodule.mem_sup] at h
  obtain ⟨u, hu, v, hv, he⟩ := h
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp hu
  have hz : x - r ^ n * y ∈ span {d} := by
    rw [mem_span_singleton]
    apply ht
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← he, add_sub_cancel_left]
    exact mem_span_singleton.mp hv
  rw [span_singleton_pow, Submodule.mem_sup]
  exact ⟨_, mem_span_singleton.mpr (dvd_mul_right _ y), _, hz, add_sub_cancel _ _⟩

/-- A kernel calculation on the dense steps: vanishing of divided
Frobenius modulo `(r,d)` forces membership in the next step modulo
`r` times the current step. -/
def ModKernel (θ : D →+* D) (r : D) (hd : IsRegular d) (M : ℕ → Ideal D)
    (hM : ∀ i, M i ≤ fil θ (span {d}) i) : Prop :=
  ∀ i (x : M i), dividedFrobenius θ hd i ⟨x.val, hM i x.property⟩ ∈
    span {r} ⊔ span {d} → ∃ y ∈ M (i + 1), ∃ z ∈ M i, x.val = y + r * z

variable (hK : ModKernel θ r hd M hM)

include hr ht hK in
/-- Lift the dense kernel bound to every positive precision. -/
theorem ModKernel.lift (i n : ℕ) (x : M i)
    (hx : dividedFrobenius θ hd i ⟨x.val, hM i x.property⟩ ∈ J n) :
    ∃ y ∈ M (i + 1), ∃ z ∈ M i, x.val = y + r ^ n * z := by
  induction n generalizing x with
  | zero => exact ⟨0, (M _).zero_mem, x, x.property, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, z, hz, he⟩ := hK i x
      ((show J(n + 1) ≤ I from sup_le_sup_right
        (Ideal.pow_le_self (Nat.succ_ne_zero n)) _) hx)
    let v : fil θ (span {d}) i := ⟨y, fil_antitone i.le_succ (hM _ hy)⟩
    let w : fil θ (span {d}) i := ⟨z, hM _ hz⟩
    have e : (⟨x.val, hM i x.property⟩ : fil θ (span {d}) i) = v + r • w :=
      Subtype.ext he
    rw [e, map_add, map_smulₛₗ, hr, smul_eq_mul] at hx
    have hv : dividedFrobenius θ hd i v ∈ J(n + 1) :=
      Submodule.mem_sup_right ((dividedFrobenius_mem_span_singleton_iff hd v).mpr (hM _ hy))
    have hw := (J(n + 1)).sub_mem hx hv
    rw [add_sub_cancel_left] at hw
    obtain ⟨u, hu, t, ht', he'⟩ := ih ⟨z, hz⟩ (cancel_mem_sup_pow ht n _ hw)
    refine ⟨y + r * u, (M _).add_mem hy ((M _).mul_mem_left r hu), t, ht', ?_⟩
    change z = _ at he'
    rw [he, he', pow_succ']
    ring

variable (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ)
  (hD : IsDerivedComplete (span {r}) D)

include hd ht hθ hM hD in
theorem closure_le_fil (i : ℕ) : L i ≤ fil θ (span {d}) i := by
  rw [← iInf_fil_sup_pow hd (dvd_pow_mul_of_transverse ht) hθ hD i]
  exact iInf_mono fun _ ↦ sup_le_sup_right (hM i) _

include hr ht hK hθ in
/-- The divided map has trivial kernel on each closed grade. -/
theorem ModKernel.inf_le (i : ℕ) :
    L i ⊓ fil θ (span {d}) (i + 1) ≤ L(i + 1) := by
  refine le_iInf fun n ↦ ?_
  intro x hx
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
    (((Submodule.mem_iInf _).mp hx.1) (n + 0 * i + (i + 1)))
  let u : fil θ (span {d}) i := ⟨x, fil_antitone i.le_succ hx.2⟩
  let v : fil θ (span {d}) i := ⟨y, hM i hy⟩
  have h := dividedFrobenius_sub_mem_sup hd (dvd_pow_mul_of_transverse ht) hθ i n 1 u v
    (by change x - y ∈ _; rw [← he, add_sub_cancel_left]; exact hz)
  rw [pow_one] at h
  have hu : dividedFrobenius θ hd i u ∈ J n :=
    Submodule.mem_sup_right ((dividedFrobenius_mem_span_singleton_iff hd u).mpr hx.2)
  have hv := (J n).sub_mem hu h
  rw [sub_sub_cancel] at hv
  obtain ⟨a, ha, b, _, h'⟩ := ModKernel.lift hd hr ht M hM hK i n ⟨y, hy⟩ hv
  change y = _ at h'
  rw [← he, h', add_assoc, Submodule.mem_sup]
  refine ⟨_, ha, _, (I ^ n).add_mem ((I ^ n).mul_mem_right b ?_) ?_, rfl⟩
  · exact Ideal.pow_mem_pow (Submodule.mem_sup_left (mem_span_singleton_self r)) n
  · exact Ideal.pow_le_pow_right (by omega : n ≤ n + 0 * i + (i + 1)) hz

include hr ht hK hθ hD in
/-- Recognition by divided Frobenius after passage to the closure. -/
theorem ModKernel.closure_eq_fil (hzero : M 0 = ⊤) :
    (fun i ↦ L i) = fil θ (span {d}) := by
  apply (eq_fil_iff_grDividedFrobeniusOfLE_injective θ hd _
    (closure_le_fil hd ht M hM hθ hD) (by simp [hzero])).mpr
  intro i
  exact (grDividedFrobeniusOfLE_injective_iff _ _ _ _ i).mpr
    (ModKernel.inf_le hd hr ht M hM hK hθ i)

section Tensor

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (g : A ⊗[R] B →+* D) {φ : A →+* A} {ψ : B →+* B} {a : A} {b : B}
  (hg : ∀ x y, θ (g (x ⊗ₜ[R] y)) = g (φ x ⊗ₜ[R] ψ y))
  (ha : g (a ⊗ₜ[R] (1 : B)) = d) (hb : g ((1 : A) ⊗ₜ[R] b) = d)
  (hker : ModKernel θ r hd (fun i ↦ ((convolution R φ ψ a b).ideal i).map g)
    (map_convolution_le_fil g hg ha hb))

include hr ht hθ hD hker in
/-- A single level of kernel control on the extended algebraic convolution
identifies its closure with the Nygaard filtration. -/
theorem closedConvolution_eq_fil :
    closedConvolution g φ ψ a b r d = fil θ (span {d}) :=
  ModKernel.closure_eq_fil hd hr ht _ _ hker hθ hD (by simp [Ideal.map_top])

include hr ht hθ hD hker in
/-- Consequently the actual Nygaard graded image agrees with the pure
divided span at all finite precisions. -/
theorem range_reduceMod_grDivided_of_modKernel (hA : IsRegular a) (hB : IsRegular b)
    (i n : ℕ) :
    Set.range (fun x ↦ reduceMod r d n (grDividedFrobenius θ hd i x)) =
      (Submodule.span D (reducedGenerators g θ r d φ ψ hA hB i n) :
        Set (twist θ (D ⧸ J n))) := by
  rw [← range_closedConvolutionDivided g hg ha hb hd (dvd_pow_mul_of_transverse ht) hθ hD
    hA hB]
  have he := congrFun (closedConvolution_eq_fil hd hr ht hθ hD g hg ha hb hker) i
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x.val ∈ closedConvolution g φ ψ a b r d i := he.symm ▸ x.property
      refine ⟨⟨_, hx⟩, ?_⟩
      exact congrArg (reduceMod r d n) (grDividedFrobenius_mk θ hd x).symm
  · rintro ⟨x, rfl⟩
    let v : fil θ (span {d}) i := ⟨x.val, he ▸ x.property⟩
    exact ⟨Submodule.Quotient.mk v, congrArg (reduceMod r d n) (grDividedFrobenius_mk θ hd v)⟩

end Tensor

end TauCeti.Prismatic.Nygaard
