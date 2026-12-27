/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.PushoutNatCast
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Pushouts modulo powers after completion

An ordinary pushout followed by completion at a natural number remains
a pushout on all the corresponding finite quotients. We allow an arbitrary
model of the completion identified by a ring equivalence.
-/

public noncomputable section

open CategoryTheory

universe u

variable {A B R S D : Type u} [CommRing A] [CommRing B] [CommRing R]
  [CommRing S] [CommRing D] (p n : ℕ)

local notation "M" T:max => Ideal.span {((p ^ n : ℕ) : T)}
local notation "C" => AdicCompletion (Ideal.span {(p : S)}) S
local notation "ι" => algebraMap S (C)

namespace AdicCompletion

/-- Finite-level comparison for a model of the completion. -/
def quotientNatCastEquiv (e : C ≃+* D) : (S ⧸ M S) ≃+* (D ⧸ M D) :=
  let h : Ideal.span {(p : S)} ^ n ≤ M S := by
    rw [Ideal.span_singleton_pow, Nat.cast_pow]
  (RingEquiv.ofBijective _
    (quotientMap_algebraMap_bijective_of_pow_le (Submodule.fg_span_singleton _) h)).trans
    (Ideal.quotientEquiv ((M S).map (ι)) (M D) e (by
      rw [Ideal.map_map, Ideal.map_span_natCast]))

theorem quotientNatCastEquiv_mk (e : C ≃+* D) (x : S) :
    quotientNatCastEquiv p n e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e ((ι) x)) := by
  rw [quotientNatCastEquiv, RingEquiv.trans_apply, RingEquiv.ofBijective_apply,
    Ideal.quotientMap_mk]
  rfl

end AdicCompletion

namespace CommRingCat

variable {f : A →+* B} {g : A →+* R} {k : B →+* S} {l : R →+* S}
  (h : IsPushout (ofHom f) (ofHom g) (ofHom k) (ofHom l))
  (e : AdicCompletion (Ideal.span {(p : S)}) S ≃+* D) {a : B →+* D} {b : R →+* D}
  (ha : ∀ x, e (algebraMap S _ (k x)) = a x)
  (hb : ∀ x, e (algebraMap S _ (l x)) = b x)

local notation "F" T:max a:max => Ideal.quotientMap (M T) a Ideal.span_natCast_le_comap

include h ha hb in
/-- The pushout square of finite quotients obtained after completing the output. -/
theorem isPushout_quotientNatCast_of_completion :
    IsPushout (ofHom (F B f)) (ofHom (F R g)) (ofHom (F D a)) (ofHom (F D b)) := by
  refine (isPushout_quotientNatCast h (p ^ n)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (AdicCompletion.quotientNatCastEquiv p n e).toCommRingCatIso
    (by simp) (by simp) ?_ ?_
  · apply hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (AdicCompletion.quotientNatCastEquiv_mk p n e (k x)).trans
      (congrArg (Ideal.Quotient.mk _) (ha x))
  · apply hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (AdicCompletion.quotientNatCastEquiv_mk p n e (l x)).trans
      (congrArg (Ideal.Quotient.mk _) (hb x))

end CommRingCat
