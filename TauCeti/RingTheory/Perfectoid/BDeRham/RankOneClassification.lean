/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFTwist
public import TauCeti.RingTheory.Perfectoid.BDeRham.LineIntertwiner
public import TauCeti.RingTheory.Perfectoid.BDeRham.RankOnePair

/-!
# Rank-one Fargues classification

Every rank-one lattice pair is the realization of a twist of unique degree.
Full faithfulness then classifies all finite free BKF modules of rank one,
without a reconstruction hypothesis for higher ranks.
-/

public section

open CategoryTheory
open Ideal (span)
open scoped BDeRham TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

open BKFModule

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
  (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)

variable (X : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
  (p : WittVector p (PreTilt R p))).FullSubcategory)

/-- The Fargues functor preserves rank. -/
theorem finrank_bkfPairFunctor :
    Module.finrank ℤ_[p] ((bkfPairFunctor hε hker).obj X) =
      Module.finrank (WittVector p (PreTilt R p)) X.obj.carrier := by
  have : Module.Free (WittVector p (PreTilt R p)) X.obj.carrier := X.property
  let f := algebraMap (PreTilt R p) k
  exact finrank_etaleRealization (xiTildeWittMap p f hε) (xiTildeWittMap_frobenius p f hε) X.obj

/-- Every rank-one lattice pair is the realization of a twist of unique degree. -/
theorem existsUnique_iso_realized_twist (P : BDeRhamLatticePair.{0} p R)
    (hP : Module.finrank ℤ_[p] P = 1) :
    ∃! n : ℤ, Nonempty (P ≅ (bkfPairFunctor hε hker).obj (freeBKFTwist p ε n)) := by
  have hξ := irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span.mpr
    (ker_fontaineThetaBDeRhamPlus_eq_span R p hker)
  have hu := (coe_xiDeRhamUnit hker).trans (BDeRham.algebraMap_ainf_apply _)
  obtain ⟨m, ⟨e⟩⟩ := BDeRhamLatticePair.exists_iso_line_zpow hξ hu P hP
  obtain ⟨t⟩ := nonempty_bkfPair_twist_iso_line hε hker (-m)
  rw [neg_neg] at t
  refine ⟨-m, ⟨e ≪≫ t.symm⟩, ?_⟩
  rintro n ⟨g⟩
  obtain ⟨s⟩ := nonempty_bkfPair_twist_iso_line hε hker n
  have hm := (LatticePair.nonempty_iso_line_zpow_iff ℤ_[p] (BDeRhamPlus R p)
    hu.symm hξ.not_isUnit m (-n)).mp ⟨e.symm ≪≫ g ≪≫ s⟩
  rw [hm, neg_neg]

include hε hker hR hζ in
/-- A finite free BKF module of rank one is a twist, uniquely up to degree. -/
theorem existsUnique_iso_freeBKFTwist (hX : Module.finrank (WittVector p (PreTilt R p))
    X.obj.carrier = 1) :
    ∃! n : ℤ, Nonempty (X ≅ freeBKFTwist p ε n) := by
  have H := bkfPairFullyFaithful hε hker hR hζ
  have h := existsUnique_iso_realized_twist hε hker ((bkfPairFunctor hε hker).obj X)
    ((finrank_bkfPairFunctor hε hker X).trans hX)
  exact (existsUnique_congr fun _ ↦ H.isoEquiv.nonempty_congr).mpr h

include hε hker hR hζ in
/-- Maps to a strictly lower twist are unique. In the other direction there
are distinct maps, detected on the integral étale line. -/
theorem subsingleton_freeBKFTwist_hom_iff (m n : ℤ) :
    Subsingleton (freeBKFTwist p ε m ⟶ freeBKFTwist p ε n) ↔ n < m := by
  obtain ⟨e⟩ := nonempty_bkfPair_twist_iso_line hε hker m
  obtain ⟨d⟩ := nonempty_bkfPair_twist_iso_line hε hker n
  exact subsingleton_hom_iff_of_bkfPair_line hε hker hR hζ e d

end TauCeti.Perfectoid
