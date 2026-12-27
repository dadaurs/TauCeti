/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicCompletion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.TwistedProP

/-!
# Extending primitives from the integer lattice

For a continuous cocycle with compact pro-p coefficients, every abstract
primitive of its restriction to the integer lattice extends uniquely to a
continuous primitive. In particular, taking the zero two-cocycle extends
every crossed homomorphism. No triviality of the action is assumed.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {ι M : Type*} [Finite ι]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  (hM : IsProP p (Multiplicative M))

local notation "f" => padicLatticeCast p ι

include hM in
theorem existsUnique_continuous_primitive (z : Z2 (Multiplicative (ι → ℤ_[p])) M)
    (c : Multiplicative (ι → ℤ) → M)
    (hc : ∀ g h, f g • c h - c (g * h) + c g = z.val (f g, f h)) :
    ∃! b : Multiplicative (ι → ℤ_[p]) → M, Continuous b ∧
      (∀ g h, g • b h - b (g * h) + b g = z.val (g, h)) ∧ ∀ g, b (f g) = c g := by
  let := twistedExtensionGroup z
  have := twistedExtension_topological z
  have hE := twistedExtension_isProP z (isProP_multiplicative_pi_padicInt p ι) hM
  obtain ⟨s, hs, -⟩ := existsUnique_padicLattice_extension hE (twistedLift z f c hc)
  have e : (twistedProjection z) ∘ s = id := by
    refine (denseRange_padicLatticeCast p ι).equalizer
      ((twistedProjection z).continuous.comp s.continuous) continuous_id ?_
    funext g
    simp only [Function.comp_apply, hs, twistedProjection_lift, id_eq]
  have he (g) : (s g).2 = g :=
    (twistedProjection_apply z (s g)).symm.trans (congrFun e g)
  have hres (g) : -(s (f g)).1 = c g := by
    rw [hs, twistedLift_fst, neg_neg]
  have hcont := (continuous_fst.comp s.continuous).neg
  refine ⟨fun g ↦ -(s g).1, ⟨hcont, ?_, hres⟩, ?_⟩
  · intro g h
    simp only [map_mul, twistedExtension_mul, he, smul_neg]
    abel
  · rintro b ⟨hb, -, hr⟩
    apply (denseRange_padicLatticeCast p ι).equalizer hb hcont
    exact funext fun g ↦ (hr g).trans (hres g).symm

include hM in
theorem existsUnique_continuous_crossed (c : Multiplicative (ι → ℤ) → M)
    (hc : ∀ g h, c (g * h) = f g • c h + c g) :
    ∃! z : Z1 (Multiplicative (ι → ℤ_[p])) M, ∀ g, z.val (f g) = c g := by
  obtain ⟨b, ⟨hb, he, hr⟩, -⟩ := existsUnique_continuous_primitive hM
    (0 : Z2 (Multiplicative (ι → ℤ_[p])) M) c (fun g h ↦ by
      change f g • c h - c (g * h) + c g = 0
      rw [hc]
      abel)
  refine ⟨⟨b, mem_Z1_iff.mpr ⟨hb, ?_⟩⟩, hr, ?_⟩
  · intro g h
    have e : g • b h - b (g * h) + b g = 0 := he g h
    exact (sub_eq_zero.mp (by
      rw [← e]
      abel : g • b h + b g - b (g * h) = 0)).symm
  · intro z hz
    exact Subtype.ext ((denseRange_padicLatticeCast p ι).equalizer
      (mem_Z1_iff.mp z.property).1 hb (funext fun g ↦ (hz g).trans (hr g).symm))

end TauCeti.ContCohomology
