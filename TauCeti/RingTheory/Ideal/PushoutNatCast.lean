/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Ideal.Maps

/-!
# Reduction of pushout squares of commutative rings

Reduction modulo a natural number preserves pushout squares. In particular
a map flat modulo a given integer remains so after arbitrary base change.
-/

public section

open CategoryTheory Limits

namespace CommRingCat

universe u

variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  {f : A →+* B} {g : A →+* R} {k : B →+* S} {l : R →+* S}
  (h : IsPushout (ofHom f) (ofHom g) (ofHom k) (ofHom l)) (n : ℕ)

local notation "M" T:max => Ideal.span {(n : T)}
local notation "q" T:max => Ideal.Quotient.mk (M T)
local notation "F" T:max a:max => Ideal.quotientMap (M T) a Ideal.span_natCast_le_comap

include h in
/-- Reduction modulo an integer commutes with pushouts. -/
theorem isPushout_quotientNatCast :
    IsPushout (ofHom (F B f)) (ofHom (F R g)) (ofHom (F S k)) (ofHom (F S l)) := by
  have comm : ofHom (F B f) ≫ ofHom (F S k) = ofHom (F R g) ≫ ofHom (F S l) := by
    apply hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (q S) (ConcreteCategory.congr_hom h.w x)
  let T := PushoutCocone (ofHom (F B f)) (ofHom (F R g))
  have hc (s : T) : ofHom f ≫ ofHom (q B) ≫ s.inl = ofHom g ≫ ofHom (q R) ≫ s.inr := by
    apply hom_ext
    apply RingHom.ext
    intro a
    exact ConcreteCategory.congr_hom s.condition ((q A) a)
  let d (s : T) := h.desc _ _ (hc s)
  have hn (s : T) : M S ≤ RingHom.ker (d s).hom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    have e : (d s).hom (k n) = s.inl.hom ((q B) n) :=
      ConcreteCategory.congr_hom (h.inl_desc _ _ (hc s)) (n : B)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (n : B)), map_zero,
      map_natCast k] at e
    exact e
  let desc (s : T) := ofHom (Ideal.Quotient.lift (M S) (d s).hom fun _ hx ↦ hn s hx)
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm desc ?_ ?_ ?_⟩⟩
  · intro s
    apply hom_ext
    apply RingHom.ext
    intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ConcreteCategory.congr_hom (h.inl_desc _ _ (hc s)) b
  · intro s
    apply hom_ext
    apply RingHom.ext
    intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ConcreteCategory.congr_hom (h.inr_desc _ _ (hc s)) r
  · intro s m hm hm'
    have he : ofHom (q S) ≫ m = d s := by
      apply h.hom_ext
      · rw [show ofHom k ≫ d s = _ from h.inl_desc _ _ (hc s)]
        apply hom_ext
        apply RingHom.ext
        intro b
        exact ConcreteCategory.congr_hom hm ((q B) b)
      · rw [show ofHom l ≫ d s = _ from h.inr_desc _ _ (hc s)]
        apply hom_ext
        apply RingHom.ext
        intro r
        exact ConcreteCategory.congr_hom hm' ((q R) r)
    apply hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ConcreteCategory.congr_hom he x

include h in
/-- Flatness modulo a natural number is stable under base change. -/
theorem flat_quotientNatCast_of_isPushout (hf : (F B f).Flat) :
    (F S l).Flat :=
  MorphismProperty.of_isPushout (P := flat) (isPushout_quotientNatCast h n).flip hf

end CommRingCat
