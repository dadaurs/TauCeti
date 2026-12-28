/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Diagonal
public import TauCeti.Algebra.Category.BKFModule.EtaleDiagonal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TwistRealization
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleEquiv

/-!
# Split cyclotomic twists

A finite family of integral weights determines a finite free Breuil–Kisin–Fargues
module with diagonal Frobenius. Its invariant vectors have the explicit basis
obtained by multiplying each standard basis vector by the corresponding power of μ.
After inverting μ, the original basis thus has coordinates given by opposite powers.
-/

public section

noncomputable section

open ModuleCat Module

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  {ε : S} {ι : Type u} [Finite ι]

variable (p ε) in
/-- The split BKF module of weights `n`, with diagonal Frobenius multipliers
`ξ̃ ^ (-n i)` on the standard basis. -/
@[expose] def freeBKFSplitTwists (n : ι → ℤ) :
    (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)).FullSubcategory :=
  let V := ModuleCat.of (WittVector p S) (ι →₀ WittVector p S)
  let b : Basis ι (WittVector p S) V := Finsupp.basisSingleOne
  let u := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (xiTilde p ε)) (xiTilde p ε)).unit
  ⟨diagonal WittVector.frobenius (p : WittVector p S) b (fun i ↦ u ^ (-n i)),
    isFree_diagonal _ _ _ _⟩

variable (p ε) in
/-- The standard integral basis in the split model. -/
@[expose] def splitTwistsBasis (n : ι → ℤ) :
    Basis ι (WittVector p S) (freeBKFSplitTwists p ε n).obj.carrier :=
  Finsupp.basisSingleOne

variable [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) (hε : f ε ≠ 1)

/-- The invariant basis of a sum of twists in its original Witt coordinates. -/
theorem exists_etaleRealization_basis_splitTwists (n : ι → ℤ) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := (freeBKFSplitTwists p ε n).obj
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    ∃ t : Basis ι ℤ_[p] ((etaleRealization j hj).obj M), ∀ i,
      etaleRealizationι j hj M (t i) = (↑((isUnit_map_mu p f hε).unit ^ n i) : WittVector p k) •
        ExtendScalars.oneTmul c M.carrier (splitTwistsBasis p ε n i) := by
  intro j hj M _
  let u := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (xiTilde p ε)) (xiTilde p ε)).unit
  let V := ModuleCat.of (WittVector p S) (ι →₀ WittVector p S)
  let b : Basis ι (WittVector p S) V := Finsupp.basisSingleOne
  refine exists_etaleRealization_basis_of_diagonal M j hj (splitTwistsBasis p ε n)
    (fun i ↦ ↑(u ^ (-n i))) (diagonal_frobenius_basis WittVector.frobenius
      (p : WittVector p S) b (fun i ↦ u ^ (-n i))) (fun i ↦ (isUnit_map_mu p f hε).unit ^ n i) ?_
  intro i
  unfold j u
  rw [frobenius_map_mu_zpow p f hε, map_twist_multiplier p f hε, zpow_neg, mul_comm,
    ← mul_assoc, Units.inv_mul, one_mul]

/-- The μ-inverted comparison acts diagonally with the opposite weights. -/
theorem exists_muEtaleEquiv_splitTwists (n : ι → ℤ) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := (freeBKFSplitTwists p ε n).obj
    letI : Module.Free (WittVector p S) M.carrier := (freeBKFSplitTwists p ε n).property
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let u := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (mu p ε)) (mu p ε)).unit
    ∃ t : Basis ι ℤ_[p] ((etaleRealization j hj).obj M), ∀ i,
      muEtaleEquiv f hf v hv hε M
        (ExtendScalars.oneTmul a M.carrier (splitTwistsBasis p ε n i)) =
          (↑(u ^ (-n i)) : Localization.Away (mu p ε)) • ExtendScalars.oneTmul
            (a.comp (padicConstants p S)) ((etaleRealization j hj).obj M) (t i) := by
  intro j hj M a u
  have : Module.Free (WittVector p S) M.carrier := (freeBKFSplitTwists p ε n).property
  obtain ⟨t, ht⟩ := exists_etaleRealization_basis_splitTwists (p := p) f hε n
  refine ⟨t, fun i ↦ ?_⟩
  apply (muEtaleSpanEquiv f hf hε M).injective
  apply Subtype.ext
  let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
  let := Module.compHom ((extendScalars c).obj M.carrier) (muWittMap p f hε)
  erw [muEtaleEquiv_commutes, muOriginalSpanEquiv_oneTmul, map_smul, SetLike.val_smul,
    muEtaleSpanEquiv_oneTmul]
  change ExtendScalars.oneTmul c M.carrier (splitTwistsBasis p ε n i) =
    muWittMap p f hε (↑(u ^ (-n i))) • etaleRealizationι j hj M (t i)
  erw [ht, muWittMap_zpow, ← mul_smul, zpow_neg, Units.inv_mul, one_smul]

end TauCeti.Perfectoid
