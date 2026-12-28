/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedAlmostMultiplier
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Extension

/-!
# Extending almost multipliers by derived completeness

Suppose J ⊆ I are ideals and p acts invertibly on I/J. For derived
p-complete modules, the compatible lifts on J extend uniquely to I.
The intersection condition of Bhatt–Morrow–Scholze, Lemma 9.12, then
gives surjectivity on multiples of a distinguished element of I.
-/

public section

open TauCeti Submodule
open scoped Pointwise

variable {R : Type*} [CommRing R] {I J : Ideal R} {p f : R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Two maps from I to a derived p-complete module agreeing on J agree
everywhere if I/J is p-divisible. -/
lemma TauCeti.IsDerivedComplete.eq_of_eqOn_ideal (hM : IsDerivedComplete (Ideal.span {p}) M)
    (hdiv : ∀ a ∈ I, ∃ b ∈ I, a - p * b ∈ J) {u v : I →ₗ[R] M}
    (h : ∀ a : I, (a : R) ∈ J → u a = v a) : u = v := by
  have hK : LinearMap.range (u - v) ≤ p • LinearMap.range (u - v) := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb, hab⟩ := hdiv a a.property
    let c : I := ⟨b, hb⟩
    have he : (u - v) (a - p • c) = 0 := sub_eq_zero.mpr (h _ hab)
    rw [map_sub, map_smul, sub_eq_zero] at he
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, ⟨c, rfl⟩, he.symm⟩
  exact sub_eq_zero.mp (LinearMap.range_eq_bot.mp
    (hM.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self p) hK))

/-- Extend the canonical lift of the orbit map across a uniquely p-divisible
quotient of ideals. Neither M nor N is required to be classically complete. -/
theorem LinearMap.existsUnique_lift_of_derivedComplete [IsDomain R] (g : M →ₗ[R] N)
    (hM : IsDerivedComplete (Ideal.span {p}) M) (hN : IsDerivedComplete (Ideal.span {p}) N)
    (hJI : J ≤ I) (hdiv : ∀ a ∈ I, ∃ b ∈ I, a - p * b ∈ J)
    (hsat : ∀ a ∈ I, p * a ∈ J → a ∈ J) (hJ : J.HasCommonFactorIn)
    (hk : Module.IsTorsionBySet R (LinearMap.ker g) J)
    (hc : Module.IsTorsionBySet R (N ⧸ LinearMap.range g) J) (y : N) :
    ∃! l : I →ₗ[R] M, ∀ a : I, g (l a) = (a : R) • y := by
  let K := Submodule.comap I.subtype J
  have hK : Function.Bijective fun x : I ⧸ K ↦ p • x := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K y
      apply (Submodule.Quotient.eq K).mpr
      have h : p • a - p • b ∈ K := (Submodule.Quotient.eq K).mp hxy
      rw [← smul_sub] at h
      exact hsat _ (a - b).property h
    · intro x
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
      obtain ⟨b, hb, hab⟩ := hdiv a a.property
      exact ⟨Submodule.Quotient.mk (⟨b, hb⟩ : I),
        ((Submodule.Quotient.eq K).mpr hab).symm⟩
  obtain ⟨l, hl, huniq⟩ := g.existsUnique_lift_of_hasCommonFactorIn hJ hk hc y
  let j : K →ₗ[R] J := (I.subtype ∘ₗ K.subtype).codRestrict J fun a ↦ a.property
  obtain ⟨L, hL⟩ := hM.exists_comp_subtype_eq hK (l ∘ₗ j)
  have hrest (a : I) (ha : (a : R) ∈ J) : L a = l ⟨a, ha⟩ :=
    DFunLike.congr_fun hL (⟨a, ha⟩ : K)
  refine ⟨L, ?_, fun L' hL' ↦ ?_⟩
  · have he : g ∘ₗ L = I.subtype.smulRight y := by
      refine hN.eq_of_eqOn_ideal hdiv fun a ha ↦ ?_
      rw [LinearMap.comp_apply, hrest a ha]
      exact hl _
    exact DFunLike.congr_fun he
  · have he : L' ∘ₗ Submodule.inclusion hJI = l :=
      huniq _ fun a ↦ hL' (Submodule.inclusion hJI a)
    refine hM.eq_of_eqOn_ideal hdiv fun a ha ↦ ?_
    rw [hrest a ha]
    exact DFunLike.congr_fun he (⟨a, ha⟩ : J)

/-- The intersection over all complementary factors b with f = b a for
a in I. This formulation works without choosing quotients in R. -/
def Submodule.complementaryFactorInf (I : Ideal R) (f : R) (M : Type*)
    [AddCommGroup M] [Module R M] : Submodule R M :=
  ⨅ (a : I) (b : R) (_ : f = b * a), b • (⊤ : Submodule R M)

lemma Submodule.mem_complementaryFactorInf_iff {x : M} :
    x ∈ complementaryFactorInf I f M ↔
      ∀ a : I, ∀ b : R, f = b * a → ∃ y : M, b • y = x := by
  simp [complementaryFactorInf, Submodule.mem_iInf, Submodule.mem_smul_pointwise_iff_exists]

lemma Submodule.smul_top_le_complementaryFactorInf :
    f • (⊤ : Submodule R M) ≤ complementaryFactorInf I f M := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact mem_complementaryFactorInf_iff.mpr fun a b he ↦ ⟨a.val • y, by rw [he, mul_smul]⟩

/-- The surjectivity argument of BMS, Lemma 9.12, using the lift at f and
its compatibility with every factorization of f through an element of I. -/
theorem LinearMap.exists_smul_eq_of_complementaryFactorInf [IsDomain R] (g : M →ₗ[R] N)
    (hM : IsDerivedComplete (Ideal.span {p}) M) (hN : IsDerivedComplete (Ideal.span {p}) N)
    (hJI : J ≤ I) (hdiv : ∀ a ∈ I, ∃ b ∈ I, a - p * b ∈ J)
    (hsat : ∀ a ∈ I, p * a ∈ J → a ∈ J) (hJ : J.HasCommonFactorIn)
    (hk : Module.IsTorsionBySet R (LinearMap.ker g) J)
    (hc : Module.IsTorsionBySet R (N ⧸ LinearMap.range g) J) (hf : f ∈ I)
    (hint : complementaryFactorInf I f M = f • (⊤ : Submodule R M)) (y : N) :
    ∃ x : M, f • g x = f • y := by
  obtain ⟨L, hL, -⟩ :=
    g.existsUnique_lift_of_derivedComplete hM hN hJI hdiv hsat hJ hk hc y
  let m : I := ⟨f, hf⟩
  have hm : L m ∈ complementaryFactorInf I f M := by
    refine mem_complementaryFactorInf_iff.mpr fun a b he ↦ ⟨L a, ?_⟩
    rw [← map_smul, show b • a = m from Subtype.ext he.symm]
  rw [hint] at hm
  obtain ⟨x, _, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  exact ⟨x, (g.map_smul f x).symm.trans ((congrArg g hx).trans (hL m))⟩
