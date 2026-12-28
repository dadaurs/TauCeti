/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.SplitEquivalence
public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFTwist

/-!
# Functorial reconstruction of split lattice pairs

The inverse to split Fargues comparison produces a finite free BKF module and
lifts every pair morphism. Its counit identifies the actual comparison lattice
with the input lattice. This recovers zero, twists with their given sign, and
the unit from the standard integral line.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct
open Ideal (span)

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

/-- Reconstruct a finite free BKF module and its morphisms from split pairs. -/
def splitBKFReconstruction :
    (LatticePair.isSplitBy (xiDeRhamUnit hker) :
      ObjectProperty (BDeRhamLatticePair.{0} p R)).FullSubcategory ⥤
    (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))).FullSubcategory :=
  (splitBKFEquivalence hε hker hR hζ).inverse ⋙ (isSplitBKF p ε).ι

/-- Realizing the reconstructed BKF module recovers the input pair, naturally
in all lattice-preserving maps. -/
def splitBKFReconstructionCompIso :
    splitBKFReconstruction hε hker hR hζ ⋙ bkfPairFunctor hε hker ≅
      (LatticePair.isSplitBy (xiDeRhamUnit hker) :
        ObjectProperty (BDeRhamLatticePair.{0} p R)).ι :=
  Functor.isoWhiskerRight (splitBKFEquivalence hε hker hR hζ).counitIso
    (LatticePair.isSplitBy (xiDeRhamUnit hker)).ι

variable (X : (LatticePair.isSplitBy (xiDeRhamUnit hker) :
  ObjectProperty (BDeRhamLatticePair.{0} p R)).FullSubcategory)

/-- The reconstruction comparison maps the de Rham lattice onto the prescribed
lattice over the integral period ring. -/
theorem map_splitBKFReconstruction_lattice :
    let M := (splitBKFReconstruction hε hker hR hζ).obj X
    let e := (splitBKFReconstructionCompIso hε hker hR hζ).app X
    ((bkfPairFunctor hε hker).obj M).lattice.map
      ((e.hom.hom.baseChange (BDeRham R p)).restrictScalars (BDeRhamPlus R p)) = X.obj.lattice :=
  LatticePair.map_lattice_eq_of_iso _

/-- Every vector of the period space satisfies the original lattice condition
exactly when its image satisfies that of the input pair. -/
theorem mem_splitBKFReconstruction_lattice_iff :
    let M := (splitBKFReconstruction hε hker hR hζ).obj X
    let Y := (bkfPairFunctor hε hker).obj M
    let e := (splitBKFReconstructionCompIso hε hker hR hζ).app X
    ∀ x : BDeRham R p ⊗[ℤ_[p]] Y,
      e.hom.hom.baseChange (BDeRham R p) x ∈ X.obj.lattice ↔ x ∈ Y.lattice := by
  intro M Y e x
  exact ⟨(LatticePair.isIso_iff e.hom).mp inferInstance |>.2 x, e.hom.baseChange_mem_lattice⟩

/-- An identification with any given realization lifts to an isomorphism of
BKF modules, so the resulting Frobenius squares commute in both directions. -/
def splitBKFReconstructionIsoOfModel
    {M : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))).FullSubcategory}
    (e : X.obj ≅ (bkfPairFunctor hε hker).obj M) :
    (splitBKFReconstruction hε hker hR hζ).obj X ≅ M :=
  (bkfPairFullyFaithful hε hker hR hζ).preimageIso
    ((splitBKFReconstructionCompIso hε hker hR hζ).app X ≪≫ e)

/-- A zero pair reconstructs a zero object in the finite free BKF category. -/
theorem isZero_splitBKFReconstruction (hX : IsZero X.obj) :
    IsZero ((splitBKFReconstruction hε hker hR hζ).obj X) := by
  have := full_bkfPairFunctor hε hker hR hζ
  exact IsZero.of_full_of_faithful_of_isZero (bkfPairFunctor hε hker) _
    (hX.of_iso ((splitBKFReconstructionCompIso hε hker hR hζ).app X))

/-- The line of lattice exponent −n reconstructs the BKF twist of degree n. -/
theorem nonempty_splitBKFReconstruction_iso_twist (n : ℤ)
    (e : X.obj ≅ LatticePair.line ℤ_[p] (BDeRhamPlus R p) (xiDeRhamUnit hker ^ (-n))) :
    Nonempty ((splitBKFReconstruction hε hker hR hζ).obj X ≅ freeBKFTwist p ε n) := by
  obtain ⟨g⟩ := nonempty_bkfPair_twist_iso_line hε hker n
  exact ⟨splitBKFReconstructionIsoOfModel hε hker hR hζ X (e ≪≫ g.symm)⟩

/-- The standard integral line reconstructs the BKF unit, including its Frobenius. -/
theorem nonempty_splitBKFReconstruction_iso_unit
    (e : X.obj ≅ LatticePair.standard ℤ_[p] (BDeRhamPlus R p) (BDeRham R p) ℤ_[p]) :
    Nonempty (((splitBKFReconstruction hε hker hR hζ).obj X).obj ≅
      BKFModule.unit WittVector.frobenius (Localization.Away (xiTilde p ε))
        (p : WittVector p (PreTilt R p))) := by
  have v : X.obj ≅ LatticePair.line ℤ_[p] (BDeRhamPlus R p) (xiDeRhamUnit hker ^ (-(0 : ℤ))) := by
    refine e ≪≫ LatticePair.isoMk (LinearEquiv.refl ℤ_[p] ℤ_[p]) ?_
    intro x
    rw [LatticePair.lattice_line, LatticePair.lattice_standard, LatticePair.standardLattice_self,
      neg_zero, zpow_zero]
    simp
  obtain ⟨g⟩ := nonempty_splitBKFReconstruction_iso_twist hε hker hR hζ X 0 v
  refine ⟨(BKFModule.isFree _ _ _).ι.mapIso g ≪≫ eqToIso ?_⟩
  exact twist_zero (p : WittVector p (PreTilt R p)) (xiTilde p ε)

end TauCeti.Perfectoid
