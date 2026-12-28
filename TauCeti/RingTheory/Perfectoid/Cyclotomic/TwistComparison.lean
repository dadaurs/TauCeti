/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TwistRealization
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleEquiv

/-!
# Comparison on cyclotomic twists

On the twist of degree n, the invariant generator in the Witt specialization
is μⁿ times the original generator. Thus the comparison from the BKF module
to its étale realization sends the original generator to μ⁻ⁿ times the étale
generator, including for negative twists.
-/

public section

noncomputable section

open ModuleCat

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)

/-- The μ-inverted comparison on the generator of the twist of any integral degree. -/
theorem exists_muEtaleEquiv_twist (n : ℤ) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := twist WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S) (xiTilde p ε) n
    letI : Module.Free (WittVector p S) M.carrier :=
      inferInstanceAs (Module.Free (WittVector p S) (WittVector p S))
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let u := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (mu p ε)) (mu p ε)).unit
    ∃ e : ℤ_[p] ≃ₗ[ℤ_[p]] (etaleRealization j hj).obj M,
      muEtaleEquiv f hf v hv hε M (ExtendScalars.oneTmul a M.carrier (1 : WittVector p S)) =
        (↑(u ^ (-n)) : Localization.Away (mu p ε)) • ExtendScalars.oneTmul
          (a.comp (padicConstants p S)) ((etaleRealization j hj).obj M) (e 1) := by
  intro j hj M a u
  have : Module.Free (WittVector p S) M.carrier :=
    inferInstanceAs (Module.Free (WittVector p S) (WittVector p S))
  obtain ⟨e, he⟩ := exists_etaleRealization_twist_equiv p f hε n
  refine ⟨e, ?_⟩
  apply (muEtaleSpanEquiv f hf hε M).injective
  apply Subtype.ext
  let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
  let := Module.compHom ((extendScalars c).obj M.carrier) (muWittMap p f hε)
  erw [muEtaleEquiv_commutes, muOriginalSpanEquiv_oneTmul, map_smul, SetLike.val_smul,
    muEtaleSpanEquiv_oneTmul]
  change ExtendScalars.oneTmul c (ModuleCat.of _ _) (1 : WittVector p S) =
    muWittMap p f hε (↑(u ^ (-n))) • etaleRealizationι j hj M (e 1)
  erw [he, map_one (padicConstants p k), one_mul, muWittMap_zpow, ← map_smul
    (rankOneSpecialization c), smul_eq_mul, zpow_neg,
    Units.inv_mul, rankOneSpecialization_one]

end TauCeti.Perfectoid
