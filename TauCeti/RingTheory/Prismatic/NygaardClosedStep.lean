/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradeTransport

-- Identify the underlying Frobenius transport and closed span.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange
import all TauCeti.RingTheory.Prismatic.NygaardGradeTransport

/-!
# Intrinsic closed images of arbitrary twisted steps

Compare a transported step with the closure of the ordinary span
as soon as its cokernel is regular. The source need not be a divided
image. This distinction is needed when testing the image condition
by descent.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) (d : P.Orientation)

local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "V" => twist φ (A ⧸ span (singleton d.gen))
local notation "W" => twist ψ (B ⧸ span (singleton (Orientation.gen (d.map f))))
local notation "T" => f.completedExtension

theorem regular_twisted_step (ht : P.IsTransversal) (C : Submodule A V) :
    IsSMulRegular C (p : A) := by
  have hr := P.isTransversal_iff.mp ht
  rw [d.ideal_eq] at hr
  intro x y h
  apply Subtype.ext
  apply hr
  have he := congrArg Subtype.val h
  change Ideal.Quotient.mk _ (φ p) * (show A ⧸ span {d.gen} from x.val) =
    Ideal.Quotient.mk _ (φ p) * (show A ⧸ span {d.gen} from y.val) at he
  rwa [map_natCast, map_natCast] at he

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]
  {C : Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  (e : StepComparison (f.nygaardTransport d) d.isRegular C D)

include e in
theorem isDerivedComplete_step : IsDerivedComplete J D :=
  derivedComplete_singleFunctor_iff.mp ((derivedComplete J).prop_of_iso e.iso
    (derivedComplete_derivedCompletion_obj _ _ _))

include e in
theorem closedStep_eq_of_regular {b : B} (hb : ψ b = (d.map f).gen)
    (hr : IsSMulRegular (W ⧸ D) (p : B)) : f.closedStep d C = D := by
  have hbound : ∀ x : W ⧸ D, (p : B) ^ (0 + 1) • x = 0 → (p : B) ^ 0 • x = 0 := by
    simpa using isSMulRegular_iff_right_eq_zero_of_smul.mp hr
  have hs := (d.map f).isHausdorff_twist_quotient hb D (f.isDerivedComplete_step d e) hbound
  let g := ModuleCat.ofHom C.subtype ≫ twistQuotientMap f.comp_frobenius d.gen
  have hW := isDerivedComplete_twist_quotient Q.isDerivedComplete Q.le_comap_frobenius
    (f.toRingHom d.gen)
  have he : (completedLiftH0 f.toRingHom hJ hW g).hom.range = D := by
    have hu : completedLiftH0 f.toRingHom hJ hW g =
        (transportH0 T).map (ModuleCat.ofHom C.subtype) ≫
        ((f.nygaardTransport d).modEquiv d.isRegular).toModuleIso.hom := by
      change _ = _ ≫ ((canonicalFrobeniusTransport f.comp_frobenius hJ
        Q.isDerivedComplete Q.le_comap_frobenius d.gen).modEquiv d.isRegular).toModuleIso.hom
      erw [← completedTwistQuotientMap_homology]
      unfold completedLiftH0 completedTwistQuotientMap g
      erw [← derivedCompletedLift_pre, Functor.map_comp, Category.assoc]
    rw [hu]
    exact SetLike.coe_injective e.range
  rw [← he] at hs ⊢
  exact iInf_span_sup_pow_eq_range f.toRingHom hJ hW g hs

end TauCeti.Prism.Hom
