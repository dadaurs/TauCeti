/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Detecting elements of isogeny cokernels after base change

Let `s` be an element of a commutative ring `R`, and let `Q` be a `1`-fpd `R`-module in which
every element is killed by a power of `s`. If `s` is a nonzerodivisor, by
`TauCeti.Module.isFPD_one_and_isTorsion'_iff_exists_isogeny` these are the cokernels of maps of
finitely generated projective modules that become bijective after inverting `s`. Let `B i` be a
family of `R`-algebras in which `s` is a nonzerodivisor, and suppose that the rings `B i ⧸ s`
together detect the elements of `R ⧸ s`: an element of `R` whose image is divisible by `s` in every
`B i` is divisible by `s`. This file shows that an element `x` of `Q` is zero if `1 ⊗ x = 0` in
`B i ⊗[R] Q` for all `i`. The rings `B i` need not be flat over `R`.

For a single algebra `B`, the hypothesis says that `B ⧸ R` has no `s`-torsion, so that
`Tor₁^R(B ⧸ R, Q) = 0`.

## Main results

* `TauCeti.Module.IsFPD.eq_zero_of_forall_one_tmul_eq_zero`: the elements of `Q` are detected
  after base change to the `B i`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7.
-/

public section

open Function LinearMap TensorProduct

namespace TauCeti.Module

variable {R : Type*} [CommRing R] {s : R} {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra R (B i)]

/-- If divisibility by `s` is detected by the family `B i`, so is divisibility by its powers. -/
private theorem pow_dvd_of_forall_algebraMap (hB : ∀ i, algebraMap R (B i) s ∈ nonZeroDivisors (B i))
    (hs : ∀ a : R, (∀ i, algebraMap R (B i) s ∣ algebraMap R (B i) a) → s ∣ a) (n : ℕ) (a : R)
    (ha : ∀ i, algebraMap R (B i) s ^ n ∣ algebraMap R (B i) a) : s ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, rfl⟩ := hs a fun i ↦ (dvd_pow_self _ n.succ_ne_zero).trans (ha i)
    rw [pow_succ']
    refine mul_dvd_mul_left s (ih a fun i ↦ ?_)
    obtain ⟨c, hc⟩ := ha i
    refine ⟨c, (mul_cancel_left_mem_nonZeroDivisors (hB i)).1 ?_⟩
    rw [← map_mul, hc, pow_succ', mul_assoc]

/-- An element `y` of a finite projective module `P` is divisible by `s ^ n` if `1 ⊗ y` is divisible
by `s ^ n` in `B i ⊗[R] P` for all `i`. -/
private theorem exists_pow_smul_eq_of_forall_one_tmul {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P]
    (hB : ∀ i, algebraMap R (B i) s ∈ nonZeroDivisors (B i))
    (hs : ∀ a : R, (∀ i, algebraMap R (B i) s ∣ algebraMap R (B i) a) → s ∣ a) {n : ℕ} {y : P}
    (hy : ∀ i, ∃ z : B i ⊗[R] P, s ^ n • z = 1 ⊗ₜ y) : ∃ z, s ^ n • z = y := by
  obtain ⟨k, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  -- The coordinates of `y` in the free module are divisible by `s ^ n`.
  have h (j : Fin k) : s ^ n ∣ g y j := pow_dvd_of_forall_algebraMap hB hs n _ fun i ↦ by
    obtain ⟨z, hz⟩ := hy i
    refine ⟨TensorProduct.rid R (B i) ((proj j ∘ₗ g).lTensor (B i) z), ?_⟩
    rw [← map_pow, ← Algebra.smul_def, ← map_smul, ← map_smul, hz, lTensor_tmul, rid_tmul,
      Algebra.algebraMap_eq_smul_one, coe_comp, comp_apply, proj_apply]
  choose c hc using h
  refine ⟨f c, ?_⟩
  rw [← map_smul, ← LinearMap.id_apply (R := R) y, ← hfg, LinearMap.comp_apply]
  exact congrArg f (funext fun j ↦ (hc j).symm)

/-- If `s` is a nonzerodivisor of an `R`-algebra `S`, its powers act injectively on `S ⊗[R] P` for
projective `P`. -/
private theorem isSMulRegular_pow_tensorProduct {S P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hs : algebraMap R S s ∈ nonZeroDivisors S) (n : ℕ) : IsSMulRegular (S ⊗[R] P) (s ^ n) :=
  fun y z hyz ↦ Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S ⊗[R] P) (pow_mem hs n)
    (by simpa only [← map_pow, algebraMap_smul] using hyz)

/-- **Elements of isogeny cokernels are detected after base change.** Let `s` be an element of
`R`, let `Q` be a `1`-fpd `R`-module whose elements are killed by powers of `s`, and let `B i` be
`R`-algebras in which `s` is a nonzerodivisor. Suppose that `s` divides every element of `R` whose
image in `B i` is divisible by `s` for all `i`. Then `x : Q` is zero if `1 ⊗ x` vanishes in
`B i ⊗[R] Q` for all `i`. -/
theorem IsFPD.eq_zero_of_forall_one_tmul_eq_zero {Q : Type*} [AddCommGroup Q] [Module R Q]
    (hQ : IsFPD R Q 1) (htors : Module.IsTorsion' Q (Submonoid.powers s))
    (hB : ∀ i, algebraMap R (B i) s ∈ nonZeroDivisors (B i))
    (hs : ∀ a : R, (∀ i, algebraMap R (B i) s ∣ algebraMap R (B i) a) → s ∣ a) {x : Q}
    (hx : ∀ i, (1 : B i) ⊗ₜ[R] x = 0) : x = 0 := by
  have := hQ.isPseudoCoherentOver.finite
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R Q
  obtain ⟨_, _⟩ := IsFPD.zero_iff.mp ((IsFPD.succ_iff_ker hg).mp hQ)
  obtain ⟨_, ⟨n, rfl⟩, hsQ⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite htors
  obtain ⟨v, rfl⟩ := hg x
  have hv : s ^ n • v ∈ ker g := by rw [mem_ker, map_smul, hsQ]
  -- Since `B i ⊗[R] ker g` embeds into `B i ⊗[R] Rᵏ`, the element `s ^ n • v` of `ker g` is divisible
  -- by `s ^ n` over each `B i`, and so in `ker g`.
  obtain ⟨y, hy⟩ := exists_pow_smul_eq_of_forall_one_tmul hB hs (n := n)
    (y := (⟨s ^ n • v, hv⟩ : ker g)) fun i ↦ by
      obtain ⟨z, hz⟩ := (lTensor_exact (B i) (exact_subtype_ker_map g) hg (1 ⊗ₜ v)).1
        (by rw [lTensor_tmul, hx])
      refine ⟨z, lTensor_injective_of_forall_smul_mem_range (ker g).injective_subtype (r := s ^ n)
        (fun v ↦ by rw [Submodule.range_subtype, mem_ker, map_smul, hsQ])
        (isSMulRegular_pow_tensorProduct (hB i) n) ?_⟩
      rw [map_smul, hz, lTensor_tmul, Submodule.subtype_apply, tmul_smul]
  -- The difference `v - y` is killed by `s ^ n`. It vanishes over each `B i`, so it is divisible by
  -- `s ^ n`, and its image `g v` is zero.
  obtain ⟨w, hw⟩ := exists_pow_smul_eq_of_forall_one_tmul hB hs (n := n)
    (y := v - (y : Fin k → R)) fun i ↦ ⟨0, by
      refine (isSMulRegular_pow_tensorProduct (hB i) n ?_).symm
      simp only [smul_zero, ← tmul_smul, smul_sub, ← Submodule.coe_smul, hy, sub_self, tmul_zero]⟩
  have h := congrArg g hw
  rwa [map_smul, hsQ, map_sub, mem_ker.1 y.property, sub_zero, eq_comm] at h

end TauCeti.Module
