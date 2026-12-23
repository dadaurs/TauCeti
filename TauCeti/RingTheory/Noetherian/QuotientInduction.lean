/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Noetherian induction on quotient rings

A property of commutative rings holds for every Noetherian ring as soon as it holds for a
Noetherian ring `R` whenever it holds for all the quotients `R ⧸ I` by nonzero ideals
(`IsNoetherianRing.induction_on_quotient`). In geometric terms this is Noetherian induction on
the closed subschemes of `Spec R`: to prove a statement about `Spec R` one may assume it for
every proper closed subscheme.

The zero ring has no nonzero ideal, so for it the inductive step has no inductive hypothesis.
-/

public section

universe u

/-- **Noetherian induction on quotient rings.** Let `motive` be a property of commutative rings.
If `motive` holds for a Noetherian ring `R` whenever it holds for the quotients `R ⧸ I` by all
nonzero ideals `I`, then `motive` holds for every Noetherian ring. -/
theorem IsNoetherianRing.induction_on_quotient (R : Type u) [CommRing R] [IsNoetherianRing R]
    {motive : ∀ (R : Type u) [CommRing R], Prop}
    (quotient : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R],
      (∀ I : Ideal R, I ≠ ⊥ → motive (R ⧸ I)) → motive R) : motive R := by
  -- Induction on the kernel of a surjection from `R` onto the ring under consideration.
  suffices H : ∀ (J : Ideal R) (S : Type u) [CommRing S] (π : R →+* S),
      Function.Surjective π → RingHom.ker π = J → motive S from
    H ⊥ R (RingHom.id R) Function.surjective_id (RingHom.ker_coe_equiv (RingEquiv.refl R))
  intro J
  induction J using IsNoetherian.induction with
  | hgt J ih =>
    intro S _ π hπ hJ
    have : IsNoetherianRing S := isNoetherianRing_of_surjective R S π hπ
    refine quotient S fun I hI ↦ ih (I.comap π) ?_ (S ⧸ I) ((Ideal.Quotient.mk I).comp π)
      (Ideal.Quotient.mk_surjective.comp hπ) (by rw [← RingHom.comap_ker, Ideal.mk_ker])
    rw [← hJ, RingHom.ker_eq_comap_bot]
    exact lt_of_le_of_ne (Ideal.comap_mono bot_le)
      fun heq ↦ hI (Ideal.comap_injective_of_surjective π hπ heq).symm
