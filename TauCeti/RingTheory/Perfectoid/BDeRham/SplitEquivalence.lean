/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.LatticePair.Weights
public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFFullyFaithful
public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFSplit

/-!
# Fargues comparison on split objects

On the full subcategory of finite sums of twists up to isomorphism, Fargues
comparison is an equivalence onto the full subcategory of lattice pairs split
by an integral basis. Both subcategories retain all morphisms. In particular
the inverse functor reconstructs maps without requiring a choice of compatible
bases for different objects.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped BDeRham TauCeti.Perfectoid.ACris
open Ideal (span)

namespace TauCeti.Perfectoid

open BKFModule

section Models

variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- Finite free BKF modules isomorphic to a finite sum of twists. -/
@[expose] def isSplitBKF :
    ObjectProperty (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)).FullSubcategory :=
  fun M ↦ ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ), Nonempty (freeBKFSplitTwists p ε n ≅ M)

theorem isSplitBKF_freeBKFSplitTwists {ι : Type} [Finite ι] (n : ι → ℤ) :
    isSplitBKF p ε (freeBKFSplitTwists p ε n) :=
  ⟨ι, inferInstance, n, ⟨Iso.refl _⟩⟩

instance : (isSplitBKF p ε).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨ι, hι, n, ⟨g⟩⟩
    exact ⟨ι, hι, n, ⟨g ≪≫ e⟩⟩

end Models

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
  (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)
  {M : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))).FullSubcategory}

/-- The pair of a split BKF module is split by an integral basis. -/
theorem isSplitBy_bkfPairFunctor (hM : isSplitBKF p ε M) :
    LatticePair.isSplitBy (xiDeRhamUnit hker) ((bkfPairFunctor hε hker).obj M) := by
  obtain ⟨ι, hι, n, ⟨e⟩⟩ := hM
  obtain ⟨b, hb⟩ := exists_bkfPair_splitTwists_basis hε hker n
  exact (LatticePair.isSplitBy (xiDeRhamUnit hker)).prop_of_iso
    ((bkfPairFunctor hε hker).mapIso e) ⟨ι, n, b, hb⟩

include hR hζ in
/-- Splitting of the lattice in an integral basis detects splitting of the
original BKF module. -/
theorem isSplitBy_bkfPairFunctor_iff :
    LatticePair.isSplitBy (xiDeRhamUnit hker) ((bkfPairFunctor hε hker).obj M) ↔
      isSplitBKF p ε M := by
  refine ⟨?_, isSplitBy_bkfPairFunctor hε hker⟩
  rintro ⟨ι, n, b, hb⟩
  have := Module.Finite.finite_basis b
  exact ⟨ι, inferInstance, n, (bkfPairFullyFaithful hε hker hR hζ).isoEquiv.nonempty_congr.mpr
    (nonempty_bkfPair_splitTwists_iso hε hker n _ b hb)⟩

/-- Restriction of Fargues comparison to split objects. -/
@[expose] def splitBKFPairFunctor :
    (isSplitBKF p ε).FullSubcategory ⥤
      (LatticePair.isSplitBy (xiDeRhamUnit hker) :
        ObjectProperty (BDeRhamLatticePair.{0} p R)).FullSubcategory :=
  (LatticePair.isSplitBy (xiDeRhamUnit hker)).lift
    ((isSplitBKF p ε).ι ⋙ bkfPairFunctor hε hker)
    (fun M ↦ isSplitBy_bkfPairFunctor hε hker M.property)

instance faithful_splitBKFPairFunctor : (splitBKFPairFunctor hε hker).Faithful := by
  unfold splitBKFPairFunctor
  infer_instance

instance essSurj_splitBKFPairFunctor : (splitBKFPairFunctor hε hker).EssSurj where
  mem_essImage X := by
    obtain ⟨ι, n, b, hb⟩ := X.property
    have := Module.Finite.finite_basis b
    obtain ⟨e⟩ := nonempty_bkfPair_splitTwists_iso hε hker n X.obj b hb
    exact ⟨⟨freeBKFSplitTwists p ε n, isSplitBKF_freeBKFSplitTwists p ε n⟩,
      ⟨ObjectProperty.isoMk _ e⟩⟩

include hR hζ in
/-- Full faithfulness and realization of every split pair give the restricted
classification, without a claim about nonsplit pairs. -/
theorem isEquivalence_splitBKFPairFunctor : (splitBKFPairFunctor hε hker).IsEquivalence where
  full := by
    have := full_bkfPairFunctor hε hker hR hζ
    unfold splitBKFPairFunctor
    infer_instance

/-- The equivalence between the split BKF and split lattice-pair categories. -/
@[expose] def splitBKFEquivalence :
    (isSplitBKF p ε).FullSubcategory ≌
      (LatticePair.isSplitBy (xiDeRhamUnit hker) :
        ObjectProperty (BDeRhamLatticePair.{0} p R)).FullSubcategory :=
  haveI := isEquivalence_splitBKFPairFunctor hε hker hR hζ
  (splitBKFPairFunctor hε hker).asEquivalence

end TauCeti.Perfectoid
