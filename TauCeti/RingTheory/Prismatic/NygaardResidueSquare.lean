/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSquareTor
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionConverse
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionPushout

/-!
# Derived completed squares from ordinary residue pushouts

A square of transversal prisms which is a pushout on the four
special fibres has the full derived completed base change property
when the source special fibre is flat over the base special fibre.
The map changing the base can be nonflat.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti

open Prismatic.Nygaard

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {k : R →+* S} {f : A →+* B} {j : S →+* B}
  (h : f.comp i = j.comp k) {J : Ideal R} {I : Ideal A} (hi : J.map i ≤ I)

/-- The pushout is only required on the four ordinary residue rings. -/
@[expose] def ResiduePushout : Prop :=
  IsPushout
    (CommRingCat.ofHom (Ideal.quotientMap I i (Ideal.map_le_iff_le_comap.mp hi)))
    (CommRingCat.ofHom (Ideal.quotientMap (J.map k) k Ideal.le_comap_map))
    (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (CommRingCat.ofHom (Ideal.quotientMap (I.map f) j (square_le_comap_map h hi)))

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]

/-- The canonical derived completed comparison is an isomorphism. -/
theorem ResiduePushout.isIso_lift (hp : ResiduePushout h hi) (hI : I.FG)
    (hb : IsDerivedComplete I (viaRing f))
    (hf : Module.Flat (R ⧸ J) (viaRing
      (Ideal.quotientMap I i (Ideal.map_le_iff_le_comap.mp hi))))
    (ht : ∀ n : ℕ, 0 < n → Limits.IsZero (((Tor (ModuleCat.{u} R) n).obj (viaRing k)).obj
      (viaRing (Ideal.Quotient.mk J))))
    (hu : ∀ n : ℕ, 0 < n → Limits.IsZero (((Tor (ModuleCat.{u} A) n).obj (viaRing f)).obj
      (viaRing (Ideal.Quotient.mk I)))) :
    IsIso (derivedCompletedLift i hI hb (squareLinear h)) := by
  have hx := isGE_reduction_of_flat_factor i (Ideal.Quotient.mk I)
    (Ideal.Quotient.mk J) _ (RingHom.ext fun _ ↦ rfl) (viaRing k) ht hf
  have hy := isGE_viaRing_of_tor (Ideal.Quotient.mk I) (viaRing f) hu
  exact (isIso_derivedCompletedLift_iff_reduction hI hb (squareLinear h) hx hy).mpr
    (isIso_reduction_squareLinear_of_quotient_pushout h hi hp)

end TauCeti

namespace TauCeti.Prism.Hom

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : R)) ⊔ P₀.ideal)
local notation "l" => Ideal.quotientMap I i.toRingHom
  (Ideal.map_le_iff_le_comap.mp (le_of_eq (map_completionIdeal i)))

theorem isDerivedComplete_viaRing : IsDerivedComplete I (viaRing f.toRingHom) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have hb : IsDerivedComplete (Ideal.map (algebraMap A B) I) B := by
    change IsDerivedComplete (Ideal.map f.toRingHom I) B
    rw [f.map_completionIdeal]
    exact Q.isDerivedComplete
  change IsDerivedComplete I B
  exact (isDerivedComplete_map_iff (S := B) (M' := B)).mp hb

variable (d : P₀.Orientation) (hR : P₀.IsTransversal) (hS : Q₀.IsTransversal)
  (hP : P.IsTransversal) (hQ : Q.IsTransversal)

include d hR hS hP hQ in
theorem isIso_lift_of_residue_pushout
    (hp : ResiduePushout h i.map_completionIdeal.le)
    (hf : Module.Flat (R ⧸ J) (viaRing l))
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))] :
    IsIso (derivedCompletedLift i.toRingHom ((Submodule.fg_span_singleton _).sup P.fg_ideal)
      f.isDerivedComplete_viaRing (squareLinear h)) :=
  ResiduePushout.isIso_lift h i.map_completionIdeal.le hp
    ((Submodule.fg_span_singleton _).sup P.fg_ideal) f.isDerivedComplete_viaRing hf
    (k.tor_reduction d hR hS) (f.tor_reduction (d.map i) hP hQ)

include d hR hS hP hQ in
theorem isCompleteSquare_of_residue_pushout
    (hp : ResiduePushout h i.map_completionIdeal.le)
    (hf : Module.Flat (R ⧸ J) (viaRing l)) : IsCompleteSquare I h := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ I))
  have := f.isIso_lift_of_residue_pushout d hR hS hP hQ hp hf
  exact (IsCompleteSquare.iff_isIso_homology
    ((Submodule.fg_span_singleton _).sup P.fg_ideal) f.isDerivedComplete_viaRing).mpr inferInstance

end TauCeti.Prism.Hom
