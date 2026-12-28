/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFFullyFaithful
public import TauCeti.RingTheory.Perfectoid.BDeRham.CyclotomicUnits
public import TauCeti.RingTheory.Perfectoid.BDeRham.LineHom

/-!
# Intertwiners of BKF modules with line realizations

We give the line with lattice ξ⁻ᵐ the twist degree m, so the filtration index
is its negative. A nonzero map from twist degree m to twist degree n exists
precisely when m ≤ n. In that case every integral scalar lifts uniquely.
The isomorphism class determines the twist degree.
-/

public section

open CategoryTheory
open Ideal (span)
open scoped BDeRham

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
  (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)
  {X Y : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))).FullSubcategory} {m n : ℤ}
  (eX : (bkfPairFunctor hε hker).obj X ≅
    LatticePair.line ℤ_[p] (BDeRhamPlus R p) (xiDeRhamUnit hker ^ (-m)))
  (eY : (bkfPairFunctor hε hker).obj Y ≅
    LatticePair.line ℤ_[p] (BDeRhamPlus R p) (xiDeRhamUnit hker ^ (-n)))

include hR hζ eX eY

/-- An integral linear map in the given étale coordinates lifts to a unique
BKF morphism exactly when it is zero or the twist degrees are increasing. -/
theorem existsUnique_hom_iff_of_bkfPair_line (a : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :
    (∃! f : X ⟶ Y, (eX.inv ≫ (bkfPairFunctor hε hker).map f ≫ eY.hom).hom = a) ↔
      a = 0 ∨ m ≤ n := by
  let E := (bkfPairFullyFaithful hε hker hR hζ).homEquiv.trans (Iso.homCongr eX eY)
  have h := BDeRhamLatticePair.exists_line_hom_iff
    (ker_fontaineThetaBDeRhamPlus_eq_span R p hker)
    ((coe_xiDeRhamUnit hker).trans (BDeRham.algebraMap_ainf_apply _)) (-m) (-n) a
  rw [neg_le_neg_iff] at h
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨f, hf, -⟩
    exact ⟨E f, hf⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := E.surjective g
    exact ⟨f, rfl, fun _ h' ↦ E.injective (LatticePair.hom_ext h')⟩

/-- The Hom set is trivial precisely when the source has larger twist degree. -/
theorem subsingleton_hom_iff_of_bkfPair_line : Subsingleton (X ⟶ Y) ↔ n < m := by
  let E := (bkfPairFullyFaithful hε hker hR hζ).homEquiv.trans (Iso.homCongr eX eY)
  exact E.subsingleton_congr.trans ((BDeRhamLatticePair.subsingleton_line_hom_iff
    (ker_fontaineThetaBDeRhamPlus_eq_span R p hker)
    ((coe_xiDeRhamUnit hker).trans (BDeRham.algebraMap_ainf_apply _)) (-m) (-n)).trans
      neg_lt_neg_iff)

/-- Two BKF modules with line realizations are isomorphic exactly when the
twist degrees of the two lines coincide. -/
theorem nonempty_iso_iff_of_bkfPair_line : Nonempty (X ≅ Y) ↔ m = n := by
  let E := (bkfPairFullyFaithful hε hker hR hζ).isoEquiv.trans (Iso.isoCongr eX eY)
  have h := irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span.mpr
    (ker_fontaineThetaBDeRhamPlus_eq_span R p hker)
  exact E.nonempty_congr.trans ((LatticePair.nonempty_iso_line_zpow_iff ℤ_[p] (BDeRhamPlus R p)
    ((coe_xiDeRhamUnit hker).trans (BDeRham.algebraMap_ainf_apply _)).symm
    h.not_isUnit (-m) (-n)).trans neg_inj)

end TauCeti.Perfectoid
