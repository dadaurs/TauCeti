/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom.IntSpan

/-!
# Complexes of algebras whose differentials are combinations of multiplicative maps

Let `A` be a commutative ring. A `TauCeti.AlgComplex A` is a complex `K 0 → K 1 → ⋯` of `A`-modules
whose terms are commutative `A`-algebras and whose differentials are sums and differences of
multiplicative `A`-linear maps. Examples are the Amitsur complex of an `A`-algebra and the Čech
complex of a sheaf of `A`-algebras, whose differentials are alternating sums of homomorphisms, and
the cone of a homomorphism between two such complexes. The condition on the differentials is stable
under base change, and if a prime `p` vanishes in `A` it implies that they commute with the
Frobenius.

## Main definitions

* `TauCeti.AlgComplex A`: the complexes described above.
* `TauCeti.AlgComplex.baseChange L R`: the complex `R ⊗[A] L` of `R`-algebras.

## Main results

* `TauCeti.AlgComplex.d_pow`: if `p = 0` in `A`, then `d (x ^ p ^ e) = d x ^ p ^ e`.
-/

public section

universe u v w

open TensorProduct

namespace TauCeti

/-- A complex `K 0 → K 1 → ⋯` of modules over a commutative ring `A` whose terms are commutative
`A`-algebras and whose differentials are sums and differences of multiplicative `A`-linear maps. -/
structure AlgComplex (A : Type u) [CommRing A] where
  /-- The terms of the complex. -/
  K : ℕ → Type v
  /-- The terms are commutative rings. -/
  [commRing : ∀ n, CommRing (K n)]
  /-- The terms are `A`-algebras. -/
  [algebra : ∀ n, Algebra A (K n)]
  /-- The differential of the complex. -/
  d : ∀ n, K n →ₗ[A] K (n + 1)
  /-- The differential is an integral combination of multiplicative linear maps. -/
  d_mem : ∀ n, d n ∈ NonUnitalAlgHom.intSpan A (K n) (K (n + 1))
  /-- The composition of two successive differentials is zero. -/
  d_d : ∀ n x, d (n + 1) (d n x) = 0

namespace AlgComplex

attribute [instance] commRing algebra
attribute [simp] d_d

variable {A : Type u} [CommRing A] (L : AlgComplex.{u, v} A)

/-- The composition of two successive differentials is zero, as a linear map. -/
@[simp]
theorem d_comp_d (n : ℕ) : L.d (n + 1) ∘ₗ L.d n = 0 := LinearMap.ext (L.d_d n)

/-- The base change `R ⊗[A] L` of a complex `L` of `A`-algebras to an `A`-algebra `R`. -/
noncomputable abbrev baseChange (R : Type w) [CommRing R] [Algebra A R] :
    AlgComplex.{w, max w v} R where
  K n := R ⊗[A] L.K n
  d n := (L.d n).baseChange R
  d_mem n := NonUnitalAlgHom.baseChange_mem_intSpan R (L.d_mem n)
  d_d n x := by rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, d_comp_d]; simp

/-- If a prime `p` vanishes in `A`, then the differential commutes with the powers of the
Frobenius. -/
theorem d_pow {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0) (n e : ℕ) (x : L.K n) :
    L.d n (x ^ p ^ e) = L.d n x ^ p ^ e :=
  NonUnitalAlgHom.map_pow_of_mem_intSpan
    (by simpa using congrArg (algebraMap A (L.K (n + 1))) hp) (L.d_mem n) e x

end AlgComplex

end TauCeti
