/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedExhaustion
public import TauCeti.RingTheory.Prismatic.NygaardCompletedFamily

/-!
# Flat exhaustions from a family of divided powers

Filter the direct sum of copies of a coefficient algebra by support.
Its first term and all its successive quotients are copies of the
coefficient algebra. When this algebra is flat over the base, a family
detected and spanning modulo `p` gives a flat exhaustion over that base,
even if the family spans the target only after completion.
-/

public noncomputable section

open Ideal AdicCompletion

namespace TauCeti.Prismatic.Nygaard

section Supports

variable (K S : Type*) [CommRing K] [AddCommGroup S] [Module K S]

local notation "W" => fun n : ℕ ↦ Finsupp.supported S K (Set.Iic n)

/-- The initial support piece is the coefficient module. -/
def supportedZeroEquiv : (W) 0 ≃ₗ[K] S :=
  LinearEquiv.ofBijective ((FunLike.evalLinearMap K (ℕ →₀ S) 0).comp ((W) 0).subtype) (by
    constructor
    · intro x y h
      apply Subtype.ext
      ext i
      by_cases hi : i = 0
      · subst i
        exact h
      · have hn : i ∉ Set.Iic 0 := by simpa
        rw [(Finsupp.mem_supported' K _).mp x.property i hn,
          (Finsupp.mem_supported' K _).mp y.property i hn]
    · intro s
      exact ⟨⟨Finsupp.single 0 s, Finsupp.single_mem_supported K _ (Set.mem_Iic.mpr le_rfl)⟩,
        Finsupp.single_eq_same⟩)

/-- Taking the last coefficient identifies a successive quotient with
the coefficient module. -/
def supportedGradeEquiv (n : ℕ) :
    ((W) (n + 1) ⧸ ((W) n).comap ((W) (n + 1)).subtype) ≃ₗ[K] S := by
  let l : (W) (n + 1) →ₗ[K] S :=
    (FunLike.evalLinearMap K (ℕ →₀ S) (n + 1)).comp ((W) (n + 1)).subtype
  have hk : ((W) n).comap ((W) (n + 1)).subtype = LinearMap.ker l := by
    ext x
    change x.val ∈ (W) n ↔ x.val (n + 1) = 0
    rw [Finsupp.mem_supported']
    constructor
    · exact fun h ↦ h _ (by simp)
    · intro h i hi
      by_cases he : i = n + 1
      · exact he.symm ▸ h
      · apply (Finsupp.mem_supported' K _).mp x.property
        simp only [Set.mem_Iic] at hi ⊢
        omega
  exact (Submodule.quotEquivOfEq _ _ hk).trans
    (l.quotKerEquivOfSurjective fun s ↦
      ⟨⟨Finsupp.single _ s, Finsupp.single_mem_supported K _ (Set.mem_Iic.mpr le_rfl)⟩,
        Finsupp.single_eq_same⟩)

theorem supportedGradeEquiv_mk (n : ℕ) (c : (W) (n + 1)) :
    supportedGradeEquiv K S n (Submodule.Quotient.mk c) = c.val (n + 1) := by
  rfl

end Supports

variable (K : Type*) {S L : Type*} [CommRing K] [CommRing S] [CommRing L]
  [Algebra K S] [Algebra S L] [Algebra K L] [IsScalarTower K S L] {g : ℕ → L}
  (p : ℕ) (hp : IsLeftRegular (p : L))
  (hi : ∀ (s : Finset ℕ) (c : ℕ → S), (p : L) ∣ ∑ i ∈ s, c i • g i →
    ∀ i ∈ s, (p : S) ∣ c i)
  (hs : ∀ x : L, ∃ y ∈ Submodule.span S (Set.range g), (p : L) ∣ x - y)

local notation "I" => span (singleton (p : K))
local notation "F" => LinearMap.restrictScalars K (Finsupp.linearCombination S g)

include hp hi hs in
/-- Completion of the linear-combination map over the base ring is
bijective, without a flatness hypothesis on the coefficient algebra. -/
theorem bijective_completion_linearCombination :
    Function.Bijective (AdicCompletion.map I (F)) := by
  constructor
  · apply injective_completion_map (regular_natCast_smul p hp)
    intro x y h
    rw [LinearMap.restrictScalars_apply, Nat.cast_smul_eq_nsmul] at h
    obtain ⟨z, hz⟩ := linearCombination_reflects p hi x y
      (by rw [Nat.cast_smul_eq_nsmul]; exact h)
    exact ⟨z, by rw [hz, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩
  · apply map_surjective_of_mkQ_comp_surjective
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨u, hu, v, hv⟩ := hs z
    rw [← Finsupp.range_linearCombination] at hu
    obtain ⟨c, rfl⟩ := hu
    refine ⟨c, Eq.symm ?_⟩
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.ideal_span_singleton_smul]
    refine ⟨v, Submodule.mem_top, ?_⟩
    change (p : K) • v = _
    rw [Algebra.smul_def, map_natCast, hv]

variable [Module.Flat K S]

/-- Support filtration of a completed family over a flat coefficient ring. -/
def familyExhaustion : FlatExhaustion (p : K) (ℕ →₀ S) L where
  map := F
  complete := bijective_completion_linearCombination K p hp hi hs
  step n := Finsupp.supported S K (Set.Iic n)
  mono _ _ h := Finsupp.supported_mono (Set.Iic_subset_Iic.mpr h)
  exhaustive x := ⟨x.support.sup id, (Finsupp.mem_supported _ _).mpr fun _ h ↦
    Finset.le_sup (f := id) h⟩
  zero := Module.Flat.of_linearEquiv (supportedZeroEquiv K S)
  grade n := Module.Flat.of_linearEquiv (supportedGradeEquiv K S n)

theorem familyExhaustion_image (n : ℕ) :
    let a := familyExhaustion K (g := g) p hp hi hs
    (a.step n).map a.map = (Submodule.span S (g '' Set.Iic n)).restrictScalars K := by
  rw [Finsupp.span_image_eq_map_linearCombination]
  ext
  rfl

end TauCeti.Prismatic.Nygaard
