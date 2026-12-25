/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.ReducedSubquotient

/-!
# The filtration of a quotient module

Let `F` be an `I`-filtration of an `A`-module `M` and `P` a submodule of `M`. The images of the
steps of `F` are an `I`-filtration of `M ⧸ P` (`Ideal.Filtration.quotient`). For `P ≤ F.N b` it has
the same subquotient `N a / N b` as `F` (`Ideal.Filtration.reducedSubquotientQuotientEquiv`). In
particular, if `P = F.N h` is a step of `F`, the graded pieces of the quotient filtration are those
of `F` before this step, and zero from it on, so they are finite projective over `A ⧸ I` if those of
`F` are (`Ideal.Filtration.HasFiniteProjectiveGradedPieces.quotient`).

## Main definitions

* `Ideal.Filtration.quotient`: the filtration of `M ⧸ P` by the images of the steps.
* `Ideal.Filtration.reducedSubquotientQuotientEquiv`: the subquotients of the quotient filtration.

## Main results

* `Ideal.Filtration.HasFiniteProjectiveGradedPieces.quotient`: the quotient by a step of a
  filtration with finite projective graded pieces has finite projective graded pieces.

## References

* The Stacks project, Homology, Section 12.19 (Filtrations).
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
-/

public section

open Module TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.Filtration M) {P : Submodule A M} {a b h : ℕ}

variable (P) in
/-- The filtration of `M ⧸ P` by the images of the steps of a filtration of `M`. -/
@[expose, simps]
def quotient : I.Filtration (M ⧸ P) where
  N i := (F.N i).map P.mkQ
  mono i := Submodule.map_mono (F.mono i)
  smul_le i := by
    rw [← Submodule.map_smul'']
    exact Submodule.map_mono (F.smul_le i)

/-- For `P ≤ F.N b`, the filtration of `M` and the quotient filtration of `M ⧸ P` have the same
reduced subquotient `N a / N b`. -/
noncomputable def reducedSubquotientQuotientEquiv (a : ℕ) (hP : P ≤ F.N b) :
    F.ReducedSubquotient a b ≃ₗ[A ⧸ I] (F.quotient P).ReducedSubquotient a b :=
  have h : Function.Bijective (Submodule.Subquotient.map (p := F.N a) (q := F.N b)
      (p' := (F.quotient P).N a) (q' := (F.quotient P).N b) P.mkQ (Submodule.le_comap_map _ _)
      (Submodule.le_comap_map _ _)) :=
    ⟨(Submodule.Subquotient.map_injective_iff _ _ _).2 <| by simp [Submodule.comap_map_mkQ, hP],
      (Submodule.Subquotient.map_surjective_iff _ _ _).2 le_sup_left⟩
  LinearEquiv.baseChange A (A ⧸ I) _ _ (.ofBijective _ h)

/-- The comparison of the subquotients of `M` and of `M ⧸ P` sends `r ⊗ [x]` to `r ⊗ [x̄]`. -/
@[simp]
theorem reducedSubquotientQuotientEquiv_tmul (hP : P ≤ F.N b) (r : A ⧸ I) (x : F.N a) :
    F.reducedSubquotientQuotientEquiv a hP (r ⊗ₜ Submodule.Quotient.mk x) =
      r ⊗ₜ Submodule.Quotient.mk ⟨P.mkQ x, Submodule.mem_map_of_mem x.property⟩ := by
  rw [reducedSubquotientQuotientEquiv, LinearEquiv.baseChange_tmul]
  exact congrArg (r ⊗ₜ ·) (Submodule.Subquotient.map_mk P.mkQ _ _ x)

variable {F} in
/-- The quotient by a step of a filtration with finite projective graded pieces has finite
projective graded pieces: they are those of the filtration before this step, and zero from it
on. -/
theorem HasFiniteProjectiveGradedPieces.quotient [F.HasFiniteProjectiveGradedPieces]
    (hP : F.N h = P) : (F.quotient P).HasFiniteProjectiveGradedPieces := by
  have H (i : ℕ) : Module.Finite (A ⧸ I) ((F.quotient P).ReducedSubquotient i (i + 1)) ∧
      Module.Projective (A ⧸ I) ((F.quotient P).ReducedSubquotient i (i + 1)) := by
    obtain hi | hi := lt_or_ge i h
    · have e := F.reducedSubquotientQuotientEquiv i (hP.ge.trans (F.antitone hi))
      exact ⟨.equiv e, .of_equiv' e⟩
    · have : (F.quotient P).N i = ⊥ := 
        eq_bot_iff.2 <| Submodule.map_le_iff_le_comap.2 <| by simpa [← hP] using F.antitone hi
      have := subsingleton_reducedSubquotient (this.trans_le bot_le : _ ≤ (F.quotient P).N (i + 1))
      exact ⟨inferInstance, inferInstance⟩
  exact ⟨fun i ↦ (H i).1, fun i ↦ (H i).2⟩

end Ideal.Filtration
