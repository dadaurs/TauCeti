/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Compatible lifts of almost multipliers

For the argument of Bhatt–Morrow–Scholze, Lemma 9.12, the multipliers which
kill the kernel and cokernel must lift compatibly with division. We first
construct these lifts on an ideal J in which two elements admit a common
factor with both cofactors still in J. The lifts extend to an ideal I
containing J if multiplication by p on I/J is bijective and the modules
are derived p-complete. This avoids any idempotence assumption on I.
-/

public section

open TauCeti Submodule
open scoped Pointwise

variable {R : Type*} [CommRing R] {I J : Ideal R} {p f : R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every pair in J has a common factor in J with both cofactors in J. -/
def Ideal.HasCommonFactorIn (J : Ideal R) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∃ t ∈ J, ∃ x ∈ J, ∃ y ∈ J, a = t * x ∧ b = t * y

lemma Ideal.hasCommonFactorIn_iff :
    J.HasCommonFactorIn ↔
      ∀ a ∈ J, ∀ b ∈ J, ∃ t ∈ J, ∃ x ∈ J, ∃ y ∈ J, a = t * x ∧ b = t * y :=
  Iff.rfl

namespace LinearMap

variable [IsDomain R] (g : M →ₗ[R] N)

/-- Lift the orbit map of y through an almost isomorphism, linearly in
the multiplier. The lift is unique, even if g has nonzero kernel. -/
theorem existsUnique_lift_of_hasCommonFactorIn (hJ : J.HasCommonFactorIn)
    (hk : Module.IsTorsionBySet R (ker g) J)
    (hc : Module.IsTorsionBySet R (N ⧸ range g) J) (y : N) :
    ∃! l : J →ₗ[R] M, ∀ a : J, g (l a) = (a : R) • y := by
  have lift (a : R) (ha : a ∈ J) : ∃ z, g z = a • y :=
    (Quotient.mk_eq_zero (range g)).mp ((Quotient.mk_smul _ _ _).trans
      (@hc (Submodule.Quotient.mk y) ⟨a, ha⟩))
  have rep (a : J) : ∃ t ∈ J, ∃ b ∈ J, ∃ z, (a : R) = t * b ∧ g z = b • y := by
    obtain ⟨t, ht, b, hb, _, _, h, _⟩ := hJ a a.property a a.property
    obtain ⟨z, hz⟩ := lift b hb
    exact ⟨t, ht, b, hb, z, h, hz⟩
  choose t ht b hb z he hz using rep
  let l (a : J) := t a • z a
  have spec (a : J) (s : R) (hs : s ∈ J) (c : R) (w : M) (ha : (a : R) = s * c)
      (hw : g w = c • y) : l a = s • w := by
    obtain ⟨d, hd, u, _, v, _, hu, hv⟩ := hJ _ (ht a) _ hs
    dsimp [l]
    rw [hu, hv, mul_smul, mul_smul]
    by_cases h : d = 0
    · simp [h]
    have hbc : u * b a = v * c := by
      apply mul_left_cancel₀ h
      rw [← mul_assoc, ← mul_assoc, ← hu, ← hv, ← he, ha]
    apply sub_eq_zero.mp
    rw [← smul_sub]
    have hker : u • z a - v • w ∈ ker g := by
      rw [mem_ker, map_sub, map_smul, map_smul, hz, hw, smul_smul, smul_smul, hbc, sub_self]
    exact congrArg Subtype.val (@hk ⟨_, hker⟩ ⟨d, hd⟩)
  let L : J →ₗ[R] M :=
    { toFun := l
      map_add' := by
        intro a a'
        obtain ⟨s, hs, u, hu, v, hv, ha, ha'⟩ := hJ a a.property a' a'.property
        obtain ⟨w, hw⟩ := lift u hu
        obtain ⟨w', hw'⟩ := lift v hv
        rw [spec a s hs u w ha hw, spec a' s hs v w' ha' hw', ← smul_add]
        exact spec _ s hs (u + v) _ (by rw [Submodule.coe_add, ha, ha', mul_add])
          (by rw [map_add, hw, hw', add_smul])
      map_smul' := by
        intro r a
        change l (r • a) = r • (t a • z a)
        rw [smul_comm r]
        exact spec _ (t a) (ht a) (r * b a) _ (by
          rw [Submodule.coe_smul_of_tower, smul_eq_mul, he, mul_left_comm])
          (by rw [map_smul, hz, mul_smul]) }
  refine ⟨L, fun a ↦ ?_, fun l' hl' ↦ ?_⟩
  · change g (t a • z a) = _
    rw [map_smul, hz, smul_smul, ← he]
  · apply LinearMap.ext
    intro a
    let c : J := ⟨b a, hb a⟩
    have hca : a = t a • c := Subtype.ext (he a)
    change l' a = t a • z a
    conv_lhs => rw [hca, map_smul]
    apply sub_eq_zero.mp
    rw [← smul_sub]
    have hker : l' c - z a ∈ ker g := by
      rw [mem_ker, map_sub, hl', hz]
      exact sub_self _
    exact congrArg Subtype.val (@hk ⟨_, hker⟩ ⟨t a, ht a⟩)

end LinearMap

/-- A derived p-complete module almost zero modulo p is almost zero for J.
Taking a second factor in J keeps the p-divisions inside JM. -/
theorem Ideal.HasCommonFactorIn.isTorsionBySet_of_mod
    (hJ : J.HasCommonFactorIn) (hM : IsDerivedComplete (Ideal.span {p}) M)
    (h : ∀ a ∈ J, ∀ x : M, ∃ y, a • x = p • y) : Module.IsTorsionBySet R M J := by
  let K := J • (⊤ : Submodule R M)
  have hK : K ≤ p • K := by
    refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
    obtain ⟨t, ht, b, hb, _, _, rfl, _⟩ := hJ a ha a ha
    obtain ⟨y, hy⟩ := h b hb x
    rw [mul_smul, hy, smul_comm t p y]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨t • y, Submodule.smul_mem_smul ht Submodule.mem_top, rfl⟩
  intro x a
  have hx : (a : R) • x ∈ K := Submodule.smul_mem_smul a.property Submodule.mem_top
  rw [hM.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self p) hK] at hx
  exact hx
