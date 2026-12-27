/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Delta maps out of completed PD envelopes

Assume that the completed envelope is equipped with a delta structure
extending the one on the input ring. To test a map to a p-torsion-free,
p-adically separated ring for compatibility with delta, it suffices to
test its restriction to the input ring. Consequently such an extending
structure is unique and maps of pairs preserve the structures.
-/

public section

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra ℤ_[p] A] [DeltaRing p A] [DeltaRing p B] {I : Ideal A}

local notation "D" => Completion p I

/-- Check a delta map on the input algebra by extending the Frobenius
identity uniquely across the completed PD envelope. -/
theorem isDeltaMap_of_comp_algebraMap [DeltaRing p D]
    (h : IsDeltaMap p (algebraMap A D)) [IsHausdorff (Ideal.span {(p : B)}) B]
    (hr : IsSMulRegular B (p : B)) {f : D →+* B}
    (hf : IsDeltaMap p (f.comp (algebraMap A D))) : IsDeltaMap p f := by
  apply (isDeltaMap_iff_comp_frobenius (isLeftRegular_iff_isRegular.mp hr.isLeftRegular) f).mpr
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway
    (periodPDEnvelopeOfIdeal p I) p hr
  intro x
  change f (frobenius p D (algebraMap A D x)) = frobenius p B (f (algebraMap A D x))
  rw [← h.map_frobenius]
  exact hf.map_frobenius x

/-- The extending delta structure on a completed PD envelope is unique. -/
theorem delta_unique {δ₁ δ₂ : DeltaRing p D}
    (h₁ : @IsDeltaMap p A _ D _ _ δ₁ (algebraMap A D))
    (h₂ : @IsDeltaMap p A _ D _ _ δ₂ (algebraMap A D)) : δ₁ = δ₂ := by
  have he : @IsDeltaMap p D _ D _ δ₁ δ₂ (RingHom.id D) :=
    @isDeltaMap_of_comp_algebraMap p _ A D _ _ _ _ δ₂ I δ₁ h₁ _
      (isSMulRegular_natCast p I) (RingHom.id D) h₂
  ext1
  funext x
  exact @IsDeltaMap.map_delta p D _ D _ δ₁ δ₂ _ he x

variable [Algebra ℤ_[p] B] {J : Ideal B}

/-- A delta map of pairs induces a delta map of completed PD envelopes. -/
theorem isDeltaMap_map [DeltaRing p D] [DeltaRing p (Completion p J)]
    (hI : IsDeltaMap p (algebraMap A D))
    (hJ : IsDeltaMap p (algebraMap B (Completion p J)))
    (f : A →+* B) (hf : IsDeltaMap p f) (hi : I ≤ J.comap f) :
    IsDeltaMap p (map p f hi) := by
  apply isDeltaMap_of_comp_algebraMap hI (isSMulRegular_natCast p J)
  have e : (map p f hi).comp (algebraMap A D) =
      (algebraMap B (Completion p J)).comp f := RingHom.ext (map_algebraMap p f hi)
  rw [e]
  exact hJ.comp hf

end TauCeti.periodPDEnvelopeOfIdeal.Completion
