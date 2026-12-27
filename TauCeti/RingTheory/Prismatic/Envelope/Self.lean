/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.Basic

/-!
# Enveloping a prism along its own ideal

For the ideal of a prism the universal property of an envelope forces the
structure map itself to be invertible. The converse works even for an arbitrary
ideal. We also record the calculation after quotienting by any extended ideal.
-/

public noncomputable section

namespace TauCeti.Prism

open DeltaRing

universe u v w

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
  {C : Type v} [CommRing C] [DeltaRing p C] [Algebra B C] {Q : Prism p C} {P : Prism p B}

/-- An invertible structure map carrying the ideal into the prism ideal
exhibits an envelope for targets in any universe. -/
theorem isEnvelope_of_bijective {J : Ideal B}
    (hδ : IsDeltaMap p (algebraMap B C)) (hJ : J.map (algebraMap B C) ≤ Q.ideal)
    (h : Function.Bijective (algebraMap B C)) : IsEnvelope.{u, v, w} J Q where
  isDeltaMap := hδ
  map_le := hJ
  existsUnique _ f hf _ := by
    let e := RingEquiv.ofBijective (algebraMap B C) h
    let g := f.comp e.symm.toRingHom
    have he : g.comp (algebraMap B C) = f :=
      RingHom.ext fun x ↦ congrArg f (e.symm_apply_apply x)
    refine ⟨g, ⟨(hδ.comp_iff_of_surjective h.2).mp (he.symm ▸ hf), he⟩, ?_⟩
    intro k hk
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := h.2 y
    exact DFunLike.congr_fun (hk.2.trans he.symm) x

namespace IsEnvelope

/-- The algebra map to an envelope of a prism along its own ideal is bijective. -/
theorem bijective_algebraMap (h : IsEnvelope.{u, v, max u v} P.ideal Q) :
    Function.Bijective (algebraMap B C) := by
  let e := (isEnvelope_self P).algEquiv h
  have he : ⇑(algebraMap B C) = ⇑e := funext fun b ↦ (e.commutes b).symm
  rw [he]
  exact e.bijective

/-- For a pair which already is a prism, testing the universal property
amounts to testing the algebra map. -/
theorem iff_bijective (hδ : IsDeltaMap p (algebraMap B C))
    (hJ : P.ideal.map (algebraMap B C) ≤ Q.ideal) :
    IsEnvelope.{u, v, max u v} P.ideal Q ↔ Function.Bijective (algebraMap B C) :=
  ⟨bijective_algebraMap, isEnvelope_of_bijective hδ hJ⟩

/-- Reduction of an envelope of a prism by an extended ideal. -/
@[expose] def quotientSelfEquiv (h : IsEnvelope.{u, v, max u v} P.ideal Q) (I : Ideal B) :
    (B ⧸ I) ≃ₐ[B] C ⧸ I.map (algebraMap B C) :=
  Ideal.quotientEquivAlg _ _ ((isEnvelope_self P).algEquiv h)
    (congrArg (fun f : B →+* C ↦ I.map f) (RingHom.ext fun x ↦
      (((isEnvelope_self P).algEquiv h).commutes x).symm))

theorem quotientSelfEquiv_mk (h : IsEnvelope.{u, v, max u v} P.ideal Q) (I : Ideal B) (x : B) :
    h.quotientSelfEquiv I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk _ (algebraMap B C x) := by
  rw [quotientSelfEquiv, Ideal.quotientEquivAlg_mk]
  exact congrArg (Ideal.Quotient.mk _) (((isEnvelope_self P).algEquiv h).commutes x)

end IsEnvelope

end TauCeti.Prism
