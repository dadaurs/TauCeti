/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.DeterminantLine
public import TauCeti.RingTheory.Filtration.Quotient

/-!
# The determinant line of the filtration of a quotient module

Let `F` be an `I`-filtration of `M` with finite projective graded pieces, and let `P` be a submodule
of the step `F.N h`. The first `h` graded pieces of the filtration of `M ⧸ P` by the images of the
steps (`Ideal.Filtration.quotient`) are those of `F`. So the determinant lines of `h` steps agree
(`Ideal.Filtration.detLineQuotientEquiv`).

For `P = F.N h` the quotient filtration again has finite projective graded pieces, by
`Ideal.Filtration.HasFiniteProjectiveGradedPieces.quotient`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
-/

public section

open TauCeti

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces] {P : Submodule A M}
  [(F.quotient P).HasFiniteProjectiveGradedPieces] {h : ℕ}

/-- For `P ≤ F.N h`, the determinant lines of the first `h` steps of `F` and of the quotient
filtration of `M ⧸ P` agree. -/
noncomputable def detLineQuotientEquiv (hP : P ≤ F.N h) :
    F.detLine h ≃ₗ[A ⧸ I] (F.quotient P).detLine h :=
  PiTensorProduct.congr fun i : Fin h ↦
    (F.reducedSubquotientQuotientEquiv i
      (hP.trans (F.antitone i.isLt))).projectiveDeterminantCongr

/-- The identification of the determinant lines of `F` and of its quotient filtration acts
factorwise on pure tensors, by the determinants of the identifications of the graded pieces. -/
@[simp]
theorem detLineQuotientEquiv_tprod (hP : P ≤ F.N h)
    (x : ∀ i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    detLineQuotientEquiv hP (PiTensorProduct.tprod (A ⧸ I) x) =
      PiTensorProduct.tprod (A ⧸ I) fun i : Fin h ↦
        (F.reducedSubquotientQuotientEquiv i
          (hP.trans (F.antitone i.isLt))).projectiveDeterminantCongr (x i) := by
  simp [detLineQuotientEquiv]

end Ideal.Filtration
