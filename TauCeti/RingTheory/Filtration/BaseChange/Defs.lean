/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.ReducedSubquotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.Filtration.BaseChange

/-!
# The base change of an `I`-filtration

Let `F` be an `I`-filtration of an `A`-module `M` and `A'` a commutative `A`-algebra. The
`A'`-spans of the steps of `F` are an `I A'`-filtration of `A' ⊗[A] M`
(`Ideal.Filtration.baseChange`). If `F` has finite projective graded pieces over `A ⧸ I`, begins
with `M`, and `A' ⊗[A] I → A' ⊗[A] A` is injective, that is, `Tor₁^A(A', A ⧸ I) = 0`, then the base
change has finite projective graded pieces over `A' ⧸ I A'`
(`Ideal.Filtration.hasFiniteProjectiveGradedPieces_baseChange`).

For the filtrations with graded pieces of prescribed ranks this is
`Ideal.DemazureFiltration.baseChange`. The version here has no condition on the ranks, so it applies
to every filtration by some of the steps of a Demazure filtration.

## Main definitions

* `Ideal.Filtration.baseChange`: the filtration of `A' ⊗[A] M` by the `A'`-spans of the steps.

## Main results

* `Ideal.Filtration.HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective`: the steps embed
  after base change.
* `Ideal.Filtration.hasFiniteProjectiveGradedPieces_baseChange`: the base change has finite
  projective graded pieces.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open Function TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]

/-- The base change of an `I`-filtration of `M` to `A'`: the filtration of `A' ⊗[A] M` by the
`A'`-spans of the steps, for the ideal `I A'`. -/
@[expose, simps]
noncomputable def baseChange (F : I.Filtration M) (A' : Type*) [CommRing A'] [Algebra A A'] :
    (I.map (algebraMap A A')).Filtration (A' ⊗[A] M) where
  N i := (F.N i).baseChange A'
  mono i := Submodule.baseChange_mono A' (F.mono i)
  smul_le i := by
    rw [← Submodule.baseChange_smul]
    exact Submodule.baseChange_mono A' (F.smul_le i)

variable {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces]

/-- The steps of a filtration `F` of `M = F.N 0` with finite projective graded pieces embed after
tensoring with `P` if `P ⊗[A] I → P ⊗[A] A` is injective. -/
theorem HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective {P : Type*} [AddCommGroup P]
    [Module A P] (hI : Injective (I.subtype.lTensor P)) (h₀ : F.N 0 = ⊤) (i : ℕ) :
    Injective ((F.N i).subtype.lTensor P) :=
  F.lTensor_subtype_N_injective hI h₀ i fun j _ ↦ projective_reducedSubquotient_succ j

/-- If `A' ⊗[A] I → A' ⊗[A] A` is injective, the base change to `A'` of a filtration of `M = F.N 0`
with finite projective graded pieces has finite projective graded pieces. -/
theorem hasFiniteProjectiveGradedPieces_baseChange {A' : Type*} [CommRing A'] [Algebra A A']
    (hI : Injective (I.subtype.lTensor A')) (h₀ : F.N 0 = ⊤) :
    (F.baseChange A').HasFiniteProjectiveGradedPieces :=
  .baseChange (.refl A' _) (HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective hI h₀)
    fun _ ↦ by simp

end Ideal.Filtration
