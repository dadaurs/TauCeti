/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AlgComplex.FrobeniusExact

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The cone of a homomorphism of complexes of algebras

Let `P` and `E` be complexes of algebras as in `TauCeti.AlgComplex`, and let
`b n : P.K n → E.K (n + 1)` be homomorphisms of algebras which commute with the differentials. So
`b` is a homomorphism from `P` to a shift of `E`. Its cone is the complex with terms `P.K n × E.K n`
and differential `(x, y) ↦ (d x, b x - d y)`. The differential is again a combination of
multiplicative maps, although its components do not preserve `1`, so the cone is a complex of
algebras in the same sense.

If all `b n` are surjective, then the cone replaces the kernel of `b`. The kernel is a complex of
ideals and not of unital algebras, and it does not commute with base change. The cone does, so the
results on complexes of algebras apply to it. The main result here is that the cone is exact up to
Frobenius if and only if the kernel is, provided that `E.K 0 = 0` and that the prime `p` in question
vanishes in the base ring.

## Main definitions

* `TauCeti.AlgComplex.cone`: the cone.
* `TauCeti.AlgComplex.shift`: the complex `0 → K 0 → K 1 → ⋯`. The cone of a homomorphism of
  complexes `P → Q` is the cone in the above sense for `E = Q.shift`.

## Main results

* `NonUnitalAlgHom.prod_mem_intSpan`: a map to a product whose components are integral
  combinations of multiplicative maps is again such.
* `TauCeti.AlgComplex.frobExact_cone_iff`: if the prime `p` vanishes in the base ring, all `b n` are
  surjective and `E.K 0 = 0`, then the cone is exact up to Frobenius if and only if the kernel of
  `b` is.
* `TauCeti.AlgComplex.FrobExact.baseChange_cone`: to show that the base change of a cone is exact up
  to Frobenius, one can use the cone of the base change.
-/

public section

universe u v w

open TensorProduct

/-! ### Products of integral combinations of multiplicative maps -/

namespace NonUnitalAlgHom

variable {R A B C : Type*} [CommSemiring R]

/-- The first projection of a product is multiplicative. -/
theorem fst_mem_intSpan [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocSemiring B]
    [Module R B] : LinearMap.fst R A B ∈ intSpan R (A × B) A :=
  mem_intSpan_of_map_mul fun _ _ ↦ rfl

/-- The second projection of a product is multiplicative. -/
theorem snd_mem_intSpan [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocRing B]
    [Module R B] : LinearMap.snd R A B ∈ intSpan R (A × B) B :=
  mem_intSpan_of_map_mul fun _ _ ↦ rfl

/-- The map `x ↦ (f x, g x)` is an integral combination of multiplicative maps if `f` and `g`
are. -/
theorem prod_mem_intSpan [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocRing B]
    [Module R B] [NonUnitalNonAssocRing C] [Module R C] {f : A →ₗ[R] B} {g : A →ₗ[R] C}
    (hf : f ∈ intSpan R A B) (hg : g ∈ intSpan R A C) : f.prod g ∈ intSpan R A (B × C) := by
  have hinl : LinearMap.inl R B C ∈ intSpan R B (B × C) :=
    mem_intSpan_of_map_mul fun _ _ ↦ by simp
  have hinr : LinearMap.inr R B C ∈ intSpan R C (B × C) :=
    mem_intSpan_of_map_mul fun _ _ ↦ by simp
  convert add_mem (comp_mem_intSpan hinl hf) (comp_mem_intSpan hinr hg) using 1
  ext <;> simp

end NonUnitalAlgHom

namespace TauCeti.AlgComplex

variable {A : Type u} [CommRing A]

/-! ### The shift -/

/-- The terms of the complex `L.shift`. -/
abbrev shiftK (L : AlgComplex.{u, v} A) : ℕ → Type v
  | 0 => PUnit
  | n + 1 => L.K n

instance (L : AlgComplex.{u, v} A) : ∀ n, CommRing (L.shiftK n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | n + 1 => inferInstanceAs (CommRing (L.K n))

instance (L : AlgComplex.{u, v} A) : ∀ n, Algebra A (L.shiftK n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | n + 1 => inferInstanceAs (Algebra A (L.K n))

/-- The complex `0 → K 0 → K 1 → ⋯`, whose term of degree `n + 1` is `L.K n`. -/
abbrev shift (L : AlgComplex.{u, v} A) : AlgComplex.{u, v} A where
  K := L.shiftK
  d
    | 0 => 0
    | n + 1 => L.d n
  d_mem
    | 0 => zero_mem _
    | n + 1 => L.d_mem n
  d_d
    | 0, _ => map_zero _
    | n + 1, x => L.d_d n x

/-! ### The cone -/

/-- The cone of a homomorphism `b` from `P` to a shift of `E`, given by homomorphisms of algebras
`b n : P.K n → E.K (n + 1)`. Its terms are the algebras `P.K n × E.K n`, and its differential is
`(x, y) ↦ (d x, b x - d y)`. -/
abbrev cone (P : AlgComplex.{u, v} A) (E : AlgComplex.{u, w} A)
    (b : ∀ n, P.K n →ₐ[A] E.K (n + 1)) (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) :
    AlgComplex.{u, max v w} A where
  K n := P.K n × E.K n
  d n := (P.d n ∘ₗ .fst A _ _).prod ((b n).toLinearMap ∘ₗ .fst A _ _ - E.d n ∘ₗ .snd A _ _)
  d_mem n := NonUnitalAlgHom.prod_mem_intSpan
    (NonUnitalAlgHom.comp_mem_intSpan (P.d_mem n) NonUnitalAlgHom.fst_mem_intSpan)
    (sub_mem (NonUnitalAlgHom.comp_mem_intSpan (b n).toLinearMap_mem_intSpan
        NonUnitalAlgHom.fst_mem_intSpan)
      (NonUnitalAlgHom.comp_mem_intSpan (E.d_mem n) NonUnitalAlgHom.snd_mem_intSpan))
  d_d n x := by simp [hb]

variable {P : AlgComplex.{u, v} A} {E : AlgComplex.{u, w} A} {b : ∀ n, P.K n →ₐ[A] E.K (n + 1)}
  {hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)} {p : ℕ}

/-- Let `p` be a prime which vanishes in `A`. Suppose that all `b n` are surjective and that
`E.K 0 = 0`. Then the cone of `b` is exact up to Frobenius if and only if the kernel of `b` is:
every cocycle `x` of positive degree with `b x = 0` has a `p ^ e`-th power which is the coboundary
of some `u` with `b u = 0`. -/
theorem frobExact_cone_iff [Fact p.Prime] (hp : (p : A) = 0) (h₀ : Subsingleton (E.K 0))
    (hsurj : ∀ n, Function.Surjective (b n)) :
    (cone P E b hb).FrobExact p ↔ ∀ (n : ℕ) (x : P.K (n + 1)), b (n + 1) x = 0 →
      P.d (n + 1) x = 0 → ∃ (e : ℕ) (u : P.K n), b n u = 0 ∧ P.d n u = x ^ p ^ e := by
  have hp₀ (e : ℕ) : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  refine frobExact_iff.trans ⟨fun h n x hbx hdx ↦ ?_, fun h n ⟨x, y⟩ hz ↦ ?_⟩
  · -- A primitive `(u, w)` of a power of `(x, 0)` gives a primitive in the kernel, by lifting `w`.
    obtain ⟨e, ⟨u, w⟩, hw⟩ := h n (x, 0) (by simp [hbx, hdx])
    obtain ⟨hu, huw⟩ : P.d n u = x ^ p ^ e ∧ b n u = E.d n w := by
      simpa [Prod.ext_iff, zero_pow (hp₀ e), sub_eq_zero] using hw
    cases n with
    | zero => exact ⟨e, u, by rw [huw, Subsingleton.elim w 0, map_zero], hu⟩
    | succ m =>
      obtain ⟨v, rfl⟩ := hsurj m w
      exact ⟨e, u - P.d m v, by rw [map_sub, hb, huw, sub_self], by rw [map_sub, d_d, sub_zero, hu]⟩
  · -- If `y = b v`, then `x - d v` lies in the kernel.
    obtain ⟨hx, hxy⟩ : P.d (n + 1) x = 0 ∧ b (n + 1) x = E.d (n + 1) y := by
      simpa [Prod.ext_iff, sub_eq_zero] using hz
    obtain ⟨v, rfl⟩ := hsurj n y
    obtain ⟨e, u, hbu, hu⟩ := h n (x - P.d n v) (by rw [map_sub, hb, hxy, sub_self])
      (by rw [map_sub, hx, d_d, sub_zero])
    have hpK : (p : P.K (n + 1)) = 0 := by simpa using congrArg (algebraMap A (P.K (n + 1))) hp
    have hadd := add_pow_prime_pow_eq (Fact.out : p.Prime) (x - P.d n v) (P.d n v) e
    rw [sub_add_cancel, hpK, zero_mul, zero_mul, zero_mul, add_zero] at hadd
    exact ⟨e, (u + v ^ p ^ e, 0), by simp [hbu, hu, P.d_pow hp, hadd]⟩

variable (b) in
/-- The base change of a homomorphism of complexes commutes with the differentials. -/
theorem map_baseChange_d (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) (R : Type*)
    [CommRing R] [Algebra A R] (n : ℕ) (x : R ⊗[A] P.K n) :
    Algebra.TensorProduct.map (.id R R) (b (n + 1)) ((P.baseChange R).d n x) =
      (E.baseChange R).d (n + 1) (Algebra.TensorProduct.map (.id R R) (b n) x) := by
  induction x with
  | tmul r x => simp [hb]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change to an `A`-algebra `R` of the cone of `b` is exact up to Frobenius if the cone of
the base change of `b` is. -/
theorem FrobExact.baseChange_cone {R : Type*} [CommRing R] [Algebra A R]
    (h : (cone (P.baseChange R) (E.baseChange R)
      (fun n ↦ Algebra.TensorProduct.map (.id R R) (b n)) (map_baseChange_d b hb R)).FrobExact p) :
    ((cone P E b hb).baseChange R).FrobExact p := by
  let e (n : ℕ) := (Algebra.TensorProduct.prodRight A R R (P.K n) (E.K n)).toRingEquiv
  refine h.of_ringEquiv (fun n ↦ (e n).symm) fun n x ↦ ?_
  refine (e (n + 1)).symm_apply_eq.mpr ?_
  obtain ⟨x, rfl⟩ := (e n).surjective x
  rw [RingEquiv.symm_apply_apply]
  induction x with
  | tmul r x => simp [e, Algebra.TensorProduct.prodRight_tmul, tmul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.AlgComplex
