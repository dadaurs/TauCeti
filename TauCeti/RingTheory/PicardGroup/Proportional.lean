/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-!
# Proportional families in invertible modules

Let `P` and `Q` be invertible modules over a commutative semiring `R`, spanned by families `p i` and
`q i` with the same index set. There is an isomorphism `P ≃ Q` which sends each `p i` to `q i` if
and only if `p i ⊗ q j = p j ⊗ q i` in `P ⊗ Q` for all `i` and `j`. For vectors `p`, `q` in
`R ^ n` over a ring `R` whose entries generate the unit ideal this says that `p` and `q` are
proportional if and only if the two-by-two minors `p i * q j - p j * q i` vanish.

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

variable {R P Q ι : Type*} [CommSemiring R] [AddCommMonoid P] [AddCommMonoid Q] [Module R P]
  [Module R Q] {p : ι → P} {q : ι → Q}

/-- If `p i ⊗ q j = p j ⊗ q i` for all `i` and `j`, and the `p i` span the invertible module `P`,
then equal linear combinations of the `p i` give equal linear combinations of the `q i`. -/
private theorem linearCombination_eq_of_tmul_eq [Module.Invertible R P]
    (hp : Submodule.span R (Set.range p) = ⊤) (h : ∀ i j, p i ⊗ₜ[R] q j = p j ⊗ₜ q i) {c d : ι →₀ R}
    (hc : Finsupp.linearCombination R p c = Finsupp.linearCombination R p d) :
    Finsupp.linearCombination R q c = Finsupp.linearCombination R q d := by
  -- `p j ⊗ ∑ c i • q i = (∑ c i • p i) ⊗ q j`.
  have hj (j : ι) (c : ι →₀ R) : p j ⊗ₜ[R] Finsupp.linearCombination R q c =
      Finsupp.linearCombination R p c ⊗ₜ q j := by
    have e : (TensorProduct.mk R P Q (p j)) ∘ₗ Finsupp.linearCombination R q =
        (TensorProduct.mk R P Q).flip (q j) ∘ₗ Finsupp.linearCombination R p :=
      Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring (by simp [h i j])
    simpa using LinearMap.congr_fun e c
  have h0 : (TensorProduct.mk R P Q).flip (Finsupp.linearCombination R q c) =
      (TensorProduct.mk R P Q).flip (Finsupp.linearCombination R q d) :=
    LinearMap.ext_on_range hp fun j ↦ by simp [hj, hc]
  -- `1 = ∑ φ k (x k)` for some `φ k` in the dual of `P` and `x k ∈ P`, and the two combinations
  -- agree after multiplication by each `φ k (x k)`.
  obtain ⟨t, ht⟩ := (bijective (R := R) (M := P)).surjective 1
  have h1 : (contractLeft R P).smulRight (Finsupp.linearCombination R q c) =
      (contractLeft R P).smulRight (Finsupp.linearCombination R q d) :=
    TensorProduct.ext' fun φ x ↦ by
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
    have hs (x : P) : Finsupp.linearCombination R p (Function.surjInv hp' x) = x :=
      Function.surjInv_eq hp' x
    -- The map sends `∑ c i • p i` to `∑ c i • q i`.
    let l : P →ₗ[R] Q :=
      { toFun x := Finsupp.linearCombination R q (Function.surjInv hp' x)
        map_add' x y := by
          rw [← map_add]
          exact linearCombination_eq_of_tmul_eq hp h (by simp [hs])
        map_smul' r x := by
          rw [← map_smul]
          exact linearCombination_eq_of_tmul_eq hp h (by simp [hs]) }
    have hl (i : ι) : l (p i) = q i :=
      (linearCombination_eq_of_tmul_eq hp h (d := Finsupp.single i 1) (by simp [hs])).trans
        (by simp)
    have hl' : Function.Surjective l := by
      rw [← LinearMap.range_eq_top, ← top_le_iff, ← hq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hl i⟩
    exact ⟨.ofBijective l (bijective_of_surjective hl'), hl⟩

end Module.Invertible
