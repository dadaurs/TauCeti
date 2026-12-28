/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Idempotents
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplexPair
import TauCeti.CategoryTheory.Retract.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Direct summands of Breuil–Kisin–Fargues lattice pairs

A retract of a pair in the image of the integral realization is itself realized. Full
faithfulness lifts the projector to a Frobenius-compatible idempotent, which splits
because the Witt vectors of the tilt form a local ring. Over `𝓞_ℂ_[p]` we also lift
the prescribed inclusion and projection to a splitting of the original module.
-/

public section

open CategoryTheory
open Ideal (span)
open scoped BDeRham TauCeti.Perfectoid.ACris

universe u

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}

/-- The essential image of the lattice-pair comparison is closed under retracts. -/
theorem bkfPairFunctor_essImage_isStableUnderRetracts
    (hε : algebraMap (PreTilt R p) k ε ≠ 1)
    (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
    (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
    (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p) :
    (bkfPairFunctor hε hker).essImage.IsStableUnderRetracts := by
  have : IsLocalHom (WittVector.constantCoeff (p := p) (R := PreTilt R p)) :=
    ⟨fun _ ↦ _root_.WittVector.isUnit_iff_isUnit_coeff_zero.mpr⟩
  have : IsLocalRing (WittVector p (PreTilt R p)) :=
    RingHom.domain_isLocalRing WittVector.constantCoeff
  have := full_bkfPairFunctor hε hker hR hζ
  infer_instance

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

instance : (bkfPairFunctor hε).essImage.IsStableUnderRetracts := by
  let S := PreTilt 𝓞_ℂ_[p] p
  let k := FractionRing S
  have : IsAlgClosed k := TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := S) k
  let h := (map_ne_one_iff _ (IsFractionRing.injective S k)).mpr hε.ne_one
  exact Perfectoid.bkfPairFunctor_essImage_isStableUnderRetracts h
    (ker_fontaineTheta_eq_span_xi hε)
    (fun _ _ ↦ (_root_.PadicComplexInt.integers_normedFieldValuation
      (p := p)).exists_dvd_pow_of_not_isUnit) hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm

/-- A specified direct summand of the lattice pair lifts to a direct summand of the
finite free BKF module, compatibly with both the inclusion and the projection. -/
theorem exists_bkfRetract
    {M : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))).FullSubcategory}
    {X : BDeRhamLatticePair.{0} p 𝓞_ℂ_[p]} (r : Retract X ((bkfPairFunctor hε).obj M)) :
    ∃ N, ∃ (s : Retract N M) (e : (bkfPairFunctor hε).obj N ≅ X),
      (bkfPairFunctor hε).map s.i = e.hom ≫ r.i ∧ (bkfPairFunctor hε).map s.r = r.r ≫ e.inv := by
  let F := bkfPairFunctor hε
  obtain ⟨N, ⟨e⟩⟩ := F.essImage.prop_of_retract r (F.obj_mem_essImage M)
  let hF := Functor.FullyFaithful.ofFullyFaithful F
  exact ⟨N, hF.preimageRetract (e.retract.trans r), e, hF.map_preimage _, hF.map_preimage _⟩

end TauCeti.PadicComplexInt
