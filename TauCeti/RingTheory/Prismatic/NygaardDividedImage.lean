/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardStepGeneration
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeRange

/-!
# Actual divided images after completed base change

Once the image ideals are identified, the divided image on the target
is the H⁰ image of the completed lift of the source divided map followed
by the ordinary quotient map. This describes the image modulo all powers,
and as an adic closure for a separated quotient. There is no choice of
conjugate filtration steps in these statements.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} {I : Ideal B}
  (hf : f.comp φ = ψ.comp f) (hI : I.FG) (hB : IsDerivedComplete I B)
  (hψ : I ≤ I.comap ψ) {d : A} (hd : IsRegular d) (hb : IsRegular (f d))

/-- Source divided map with values in the twisted reduction of the target. -/
abbrev dividedImageMap (i : ℕ) := gradeToTwist φ hd i ≫ twistQuotientMap hf d

/-- The span uses the target's twisted scalar action. -/
def dividedImageSpan (i : ℕ) : Submodule B (twist ψ (B ⧸ span {f d})) :=
  Submodule.span B (Set.range (fun x ↦
    (show twist ψ (B ⧸ span {f d}) from dividedImageMap hf hd i x)))

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [hF : IsIso ((homologyFunctor (ModuleCat B) 0).map
    (completedRelativeFrobenius hf hI hB hψ))]
  (i : ℕ)
  (he : transportIdeal (derivedCompletedBaseChange I hI f)
    (canonicalFrobeniusTransport hf hI hB hψ d).unit (fil φ (span {d}) i) =
      fil ψ (span {f d}) i)

local notation "a" => canonicalFrobeniusTransport hf hI hB hψ d
local notation "T" => derivedCompletedBaseChange I hI f
local notation "W" => twist ψ (B ⧸ span (singleton (f d)))
local notation "u₀" => completedLiftH0 f hI (isDerivedComplete_twist_quotient hB hψ (f d))
  (dividedImageMap hf hd i)

include he in
/-- Equality of actual images, requiring recognition only up to this step. -/
theorem range_gradeToTwist_eq_completedLift :
    (gradeToTwist ψ hb i).hom.range = (u₀).hom.range := by
  have hu : u₀ = (transportH0 T).map (gradeToTwist φ hd i) ≫ ((a).modEquiv hd).toModuleIso.hom := by
    rw [← completedTwistQuotientMap_homology]
    unfold completedLiftH0 dividedImageMap completedTwistQuotientMap
    rw [← derivedCompletedLift_pre, Functor.map_comp, Category.assoc]
    rfl
  rw [hu]
  exact SetLike.coe_injective ((a).range_grade_of_step hd hb i he)

include he in
/-- After adding any power times the twisted ambient module, the image
is precisely the span of the ordinary images modulo that power. -/
theorem range_gradeToTwist_sup_pow (m : ℕ) :
    (gradeToTwist ψ hb i).hom.range ⊔ I ^ m • (⊤ : Submodule B W) =
      dividedImageSpan hf hd i ⊔ I ^ m • (⊤ : Submodule B W) := by
  rw [range_gradeToTwist_eq_completedLift hf hI hB hψ hd hb i he]
  exact range_completedLiftH0_sup_pow _ _ _ _ m

include he in
/-- The actual target divided image is the closure of the twisted span
when its ambient quotient is separated. -/
theorem iInf_dividedImageSpan_sup_pow
    (hs : IsHausdorff I (W ⧸ (gradeToTwist ψ hb i).hom.range)) :
    (⨅ m : ℕ, dividedImageSpan hf hd i ⊔ I ^ m • (⊤ : Submodule B W)) =
      (gradeToTwist ψ hb i).hom.range := by
  rw [range_gradeToTwist_eq_completedLift hf hI hB hψ hd hb i he] at hs ⊢
  exact iInf_span_sup_pow_eq_range _ _ _ _ hs

end TauCeti.Prismatic.Nygaard
