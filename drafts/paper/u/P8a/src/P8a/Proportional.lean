/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-!
# Proportional families in invertible modules

Let `P` and `Q` be invertible modules over a commutative ring `R`, spanned by families `p i` and
`q i` with the same index set. There is an isomorphism `P ≃ Q` which sends each `p i` to `q i` if
and only if `p i ⊗ q j = p j ⊗ q i` in `P ⊗ Q` for all `i` and `j`. For vectors `p`, `q` in
`R ^ n` whose entries generate the unit ideal this says that `p` and `q` are proportional if and
only if the two-by-two minors `p i * q j - p j * q i` vanish.

An invertible module with a spanning family is a point of projective space, and the criterion tells
when two of them give the same point.

## Main results

* `Module.Invertible.exists_linearEquiv_apply_eq_iff_tmul_eq`: the criterion.

## References

* [The Stacks Project, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
-/

public section

open TensorProduct

namespace Module.Invertible

variable {R P Q ι : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
  {p : ι → P} {q : ι → Q}

/-- If `p i ⊗ q j = p j ⊗ q i` for all `i` and `j`, and the `p i` span the invertible module `P`,
then every relation between the `p i` is a relation between the `q i`. -/
private theorem ker_linearCombination_le [Module.Invertible R P]
    (hp : Submodule.span R (Set.range p) = ⊤) (h : ∀ i j, p i ⊗ₜ[R] q j = p j ⊗ₜ q i) :
    LinearMap.ker (Finsupp.linearCombination R p) ≤
      LinearMap.ker (Finsupp.linearCombination R q) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  set b := Finsupp.linearCombination R q c with hb
  -- `p j ⊗ ∑ c i • q i = (∑ c i • p i) ⊗ q j = 0`.
  have hj (j : ι) : p j ⊗ₜ[R] b = 0 := by
    have e : (TensorProduct.mk R P Q (p j)) ∘ₗ Finsupp.linearCombination R q =
        (TensorProduct.mk R P Q).flip (q j) ∘ₗ Finsupp.linearCombination R p :=
      Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring (by simp [h i j])
    simpa [hc, hb] using LinearMap.congr_fun e c
  have h0 : (TensorProduct.mk R P Q).flip b = 0 := LinearMap.ext_on_range hp hj
  -- `1 = ∑ φ k (x k)` for some `φ k` in the dual of `P` and `x k ∈ P`, and `φ k (x k) • b = 0`.
  obtain ⟨t, ht⟩ := (bijective (R := R) (M := P)).surjective 1
  have h1 : (contractLeft R P).smulRight b = 0 := TensorProduct.ext' fun φ x ↦ by
    simpa using congr(TensorProduct.lid R Q (φ.rTensor Q $(LinearMap.congr_fun h0 x)))
  simpa [ht] using LinearMap.congr_fun h1 t

/-- **Proportional families.** Let `P` and `Q` be invertible modules spanned by the families `p i`
and `q i`. There is an isomorphism `P ≃ Q` which sends each `p i` to `q i` if and only if
`p i ⊗ q j = p j ⊗ q i` for all `i` and `j`. -/
theorem exists_linearEquiv_apply_eq_iff_tmul_eq [Module.Invertible R P] [Module.Invertible R Q]
    (hp : Submodule.span R (Set.range p) = ⊤) (hq : Submodule.span R (Set.range q) = ⊤) :
    (∃ e : P ≃ₗ[R] Q, ∀ i, e (p i) = q i) ↔ ∀ i j, p i ⊗ₜ[R] q j = p j ⊗ₜ q i := by
  refine ⟨fun ⟨e, he⟩ i j ↦ ?_, fun h ↦ ?_⟩
  · simpa [he] using congr(e.toLinearMap.lTensor P $(tmul_comm (R := R) (m₁ := p i) (m₂ := p j)))
  · have hp' : Function.Surjective (Finsupp.linearCombination R p) := by
      rwa [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    have hq' : Function.Surjective (Finsupp.linearCombination R q) := by
      rwa [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    have hker : LinearMap.ker (Finsupp.linearCombination R p) =
        LinearMap.ker (Finsupp.linearCombination R q) := by
      refine (ker_linearCombination_le hp h).antisymm (ker_linearCombination_le hq fun i j ↦ ?_)
      simpa using congr(TensorProduct.comm R P Q $(h j i))
    refine ⟨((Finsupp.linearCombination R p).quotKerEquivOfSurjective hp').symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
        (Finsupp.linearCombination R q).quotKerEquivOfSurjective hq', fun i ↦ ?_⟩
    have hi : ((Finsupp.linearCombination R p).quotKerEquivOfSurjective hp').symm (p i) =
        Submodule.Quotient.mk (Finsupp.single i 1) := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
      simp
    simp [hi]

end Module.Invertible
