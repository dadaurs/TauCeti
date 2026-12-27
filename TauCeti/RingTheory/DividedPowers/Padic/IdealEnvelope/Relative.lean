/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Completed divided power envelopes over a fixed base

We retain the algebra structure over the base when applying completed PD
envelopes to maps of pairs. Maps to a completed envelope are determined
on the original algebra by regularity of the prime on the target.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

universe u v

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A]
  {B C : CommAlgCat.{v} A} [Algebra ℤ_[p] B] [Algebra ℤ_[p] C]
  (I : Ideal B) (J : Ideal C)

/-- The completed envelope as an algebra over the original base. -/
@[expose] def relative : CommAlgCat.{v} A :=
  CommAlgCat.of A (Completion p I)

/-- The structure map of a completed envelope as a morphism over the base. -/
@[expose] def relativeUnit : B ⟶ relative p I :=
  CommAlgCat.ofHom { toRingHom := algebraMap B (Completion p I), commutes' := fun _ ↦ rfl }

theorem relativeUnit_apply (x : B) :
    (relativeUnit p I).hom x = algebraMap B (Completion p I) x := rfl

/-- Maps between completed envelopes are determined on the original algebra. -/
theorem relative_hom_ext {f g : relative p I ⟶ relative p J}
    (h : relativeUnit p I ≫ f = relativeUnit p I ≫ g) : f = g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway
    (periodPDEnvelopeOfIdeal p I) p (isSMulRegular_natCast p J)
  intro x
  exact ConcreteCategory.congr_hom h x

variable {I J} (f : B ⟶ C) (h : I.map f.hom.toRingHom ≤ J)

/-- The induced map of completed envelopes over the fixed base. -/
@[expose] def relativeMap : relative p I ⟶ relative p J :=
  CommAlgCat.ofHom {
    toRingHom := map p f.hom.toRingHom (Ideal.map_le_iff_le_comap.mp h)
    commutes' := fun a ↦
      (map_algebraMap p f.hom.toRingHom (Ideal.map_le_iff_le_comap.mp h)
        (algebraMap A B a)).trans
          (congrArg (algebraMap C (Completion p J)) (f.hom.commutes a)) }

theorem relativeMap_algebraMap (b : B) :
    (relativeMap p f h).hom (algebraMap B (Completion p I) b) =
      algebraMap C (Completion p J) (f.hom b) :=
  map_algebraMap p f.hom.toRingHom (Ideal.map_le_iff_le_comap.mp h) b

@[reassoc] theorem relativeUnit_map :
    relativeUnit p I ≫ relativeMap p f h = f ≫ relativeUnit p J := by
  ext x
  exact relativeMap_algebraMap p f h x

@[simp] theorem relativeMap_id (h : I.map (𝟙 B : B ⟶ B).hom.toRingHom ≤ I) :
    relativeMap p (𝟙 B) h = 𝟙 (relative p I) := by
  apply relative_hom_ext
  rw [relativeUnit_map, Category.id_comp, Category.comp_id]

variable {D : CommAlgCat.{v} A} [Algebra ℤ_[p] D] {K : Ideal D}

theorem relativeMap_comp (g : C ⟶ D) (hg : J.map g.hom.toRingHom ≤ K)
    (hfg : I.map (f ≫ g).hom.toRingHom ≤ K) :
    relativeMap p (f ≫ g) hfg = relativeMap p f h ≫ relativeMap p g hg := by
  apply relative_hom_ext
  rw [relativeUnit_map, relativeUnit_map_assoc, relativeUnit_map, Category.assoc]

end TauCeti.periodPDEnvelopeOfIdeal.Completion
