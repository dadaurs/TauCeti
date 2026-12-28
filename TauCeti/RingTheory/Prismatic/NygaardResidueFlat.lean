/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flatness of a quotient under change of residue scalars

A residue morphism that kills only scalar multiples from the
coefficient kernel preserves flatness over the new coefficient ring.
This applies to the Frobenius preimage of the orientation without
requiring a free basis on the residue fibre.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

variable {K L V W : Type*} [CommRing K] [CommRing L] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module L W] (σ : K →+* L) (q : V →+ W)
  (hq : Function.Surjective q) (hl : ∀ a x, q (a • x) = σ a • q x)

include hq hl in
/-- Flatness descends along a quotient presentation with principal
scalar kernel. The map of coefficient rings may be non-flat. -/
theorem flat_of_residue_quotient (hσ : Function.Surjective σ)
    (hk : ∀ x, q x = 0 → ∃ a : K, σ a = 0 ∧ ∃ y, a • y = x)
    (hV : Module.Flat K V) : Module.Flat L W := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro n c x he
  choose r hr using fun i ↦ hσ (c i)
  choose v hv using fun i ↦ hq (x i)
  have hz : q (∑ i, r i • v i) = 0 := by
    simp only [map_sum, hl, hr, hv, he]
  obtain ⟨a, ha, y, hy⟩ := hk _ hz
  let t : Option (Fin n) → K := Option.elim' (-a) r
  let u : Option (Fin n) → V := Option.elim' y v
  have hu : ∑ i, t i • u i = 0 := by
    rw [Fintype.sum_option]
    change (-a) • y + ∑ i, r i • v i = 0
    rw [neg_smul, hy, neg_add_cancel]
  obtain ⟨k, b, w, hw, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hu
  refine ⟨k, fun i j ↦ σ (b (some i) j), fun j ↦ q (w j), ?_, ?_⟩
  · intro i
    have h := congrArg q (hw (some i))
    change q (v i) = _ at h
    simpa only [map_sum, hl, hv] using h
  · intro j
    have h := congrArg σ (hb j)
    rw [Fintype.sum_option] at h
    change σ (-a * _ + ∑ i, r i * b (some i) j) = σ 0 at h
    simpa only [map_add, map_neg, map_sum, map_mul, map_zero, ha, neg_zero, zero_mul,
      zero_add, hr] using h

end TauCeti.Prismatic.Nygaard
