/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightedGenerators

-- Reuse the pure tensor division identity.
import all TauCeti.RingTheory.Prismatic.NygaardClosedConvolution

/-!
# Weighted divided Frobenius and the kernel criterion

After division the coefficient powers disappear. Linear independence
of the original divided values in the residue module thus suffices in
all filtration degrees, including for non-finite generating families.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard

variable {R K D ι : Type*} [CommRing R] [CommRing K] [CommRing D] [Algebra R D]
  {θ : D →+* D} {r d : D} {s e : R} (hd : IsRegular d)
  (he : θ (algebraMap R D e) = d) (M : ℕ → Ideal D)
  (hM : ∀ n, M n ≤ fil θ (span {d}) n) (w : ι → ℕ) (u U : ι → D)
  (hU : ∀ a, d ^ w a * U a = θ (u a))

local notation "I" => (span (singleton r) ⊔ span (singleton d))

include he hU in
theorem residueDivided_weighted (n : ℕ) (a : {a // w a ≤ n})
    (ha : weighted e w u n a ∈ M n) :
    residueDivided hd M hM r n ⟨_, ha⟩ = Ideal.Quotient.mk I (U a) := by
  rw [residueDivided_apply]
  apply congrArg (Ideal.Quotient.mk I)
  apply (dividedFrobenius_eq_iff hd).mpr
  change d ^ n * U a = θ (weighted e w u n a)
  rw [weighted, Algebra.smul_def, map_mul, map_pow, map_pow, he, ← hU, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel a.property]

variable [Algebra K (D ⧸ (span {r} ⊔ span {d}))] (σ : R →+* K)
  (hσ : ∀ a : R, algebraMap K (D ⧸ (span {r} ⊔ span {d})) (σ a) =
    Ideal.Quotient.mk (span {r} ⊔ span {d}) (θ (algebraMap R D a)))
  (hk : RingHom.ker σ ≤ span {s} ⊔ span {e}) (hs : algebraMap R D s = r)
  (hr : θ r = r)

include he hU hσ hk hs hr in
theorem modKernel_of_weighted
    (hem : ∀ n, ∀ x ∈ M n, e • x ∈ M (n + 1))
    (hm : ∀ n a, weighted e w u n a ∈ M n)
    (hspan : ∀ n, (M n).restrictScalars R ≤
      Submodule.span R (Set.range (weighted e w u n)) ⊔ (stepError M r n).restrictScalars R)
    (hind : LinearIndependent K (fun a ↦ Ideal.Quotient.mk I (U a))) :
    ModKernel θ r hd M hM := by
  refine modKernel_of_linearIndependent hd hr M hM σ hσ
    (smul_mem_stepError_of_ker M σ hs hem hk)
    (fun n a ↦ ⟨_, hm n a⟩) hspan ?_
  intro n
  simp_rw [residueDivided_weighted hd he M hM w u U hU]
  exact hind.comp _ Subtype.val_injective

variable {A B κ : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (g : A ⊗[R] B →ₐ[R] D) {φ : A →+* A} {ψ : B →+* B} {a : A} {b : B}
  (hg : ∀ x y, θ (g (x ⊗ₜ[R] y)) = g (φ x ⊗ₜ[R] ψ y))
  (ha : g (a ⊗ₜ[R] (1 : B)) = d) (hb : g ((1 : A) ⊗ₜ[R] b) = d)

local notation "F" => filtration φ (span (singleton a))
local notation "G" => filtration ψ (span (singleton b))

include hσ hk hs hr in
/-- The dense kernel calculation for convolution follows from weighted
factor generators and independence of products of their divided values.
The relative Frobenius need not be flat. -/
theorem modKernel_tensor_of_weighted (hφ : φ (algebraMap R A e) = a)
    (hdense : ∀ y : D, ∃ x, y - g x ∈ span {r} ⊔ span {algebraMap R D e})
    (t : κ → ℕ) (x X : ι → A) (y Y : κ → B)
    (hX : ∀ i, a ^ w i * X i = φ (x i)) (hY : ∀ j, b ^ t j * Y j = ψ (y j))
    (hsx : ∀ i, SpansStep R F (algebraMap R A s) i (weighted e w x i))
    (hsy : ∀ j, SpansStep R G (algebraMap R B s) j (weighted e t y j))
    (hind : LinearIndependent K (fun z ↦ Ideal.Quotient.mk I (tensorFamily g X Y z))) :
    ModKernel θ r hd (fun i ↦ ((convolution R φ ψ a b).ideal i).map g.toRingHom)
      (map_convolution_le_fil (φ := φ) (ψ := ψ) (θ := θ) (a := a) (b := b)
        (d := d) g.toRingHom hg ha hb) := by
  have hx : ∀ i, x i ∈ (F).ideal (w i) := by
    rw [filtration_ideal]
    exact fun i ↦ mem_fil_span_singleton_iff.mpr ⟨_, (hX i).symm⟩
  have hy : ∀ j, y j ∈ (G).ideal (t j) := by
    rw [filtration_ideal]
    exact fun j ↦ mem_fil_span_singleton_iff.mpr ⟨_, (hY j).symm⟩
  have heA : algebraMap R A e ∈ (F).ideal 1 := by
    rw [filtration_ideal, mem_fil_span_singleton_iff, hφ, pow_one]
  have heD : θ (algebraMap R D e) = d := by
    have heq : algebraMap R D e = g (algebraMap R A e ⊗ₜ[R] (1 : B)) :=
      (g.comp (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)).commutes e |>.symm
    rw [heq, hg, hφ, map_one, ha]
  refine modKernel_of_weighted hd heD (tensorIdeal F G g)
    (map_convolution_le_fil (φ := φ) (ψ := ψ) (θ := θ) (a := a) (b := b)
        (d := d) g.toRingHom hg ha hb) (weightSum w t) (tensorFamily g x y)
    (tensorFamily g X Y) (fun z ↦ pow_mul_map_tmul (φ := φ) (ψ := ψ) (θ := θ)
      (a := a) (b := b) (d := d) g.toRingHom hg ha hb (hX z.1) (hY z.2))
    σ hσ hk hs hr (smul_mem_tensorIdeal F G g heA)
    (weighted_tensor_mem F G g w t x y heA hx hy) ?_ hind
  rw [← hs] at hdense ⊢
  exact weighted_tensor_span F G g w t x y heA hdense hx hsx hsy

end TauCeti.Prismatic.Nygaard
