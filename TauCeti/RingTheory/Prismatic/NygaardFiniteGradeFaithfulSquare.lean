/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteGradeFaithfulPrism
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionPushoutConverse

/-!
# Residue pushouts at every order of a completed square

A completed extension square gives actual pushouts in commutative rings
modulo every power. This direction requires neither flatness nor transversality.
For transversal prisms the criterion in the other direction uses flatness of
the source special fibre. Faithful flatness of a change of base may then be
transported across an abstract completed square.
-/

public noncomputable section

open CategoryTheory Ideal

universe u

namespace TauCeti

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {k : R →+* S} {f : A →+* B} {j : S →+* B}
  {h : f.comp i = j.comp k} {J : Ideal R} {I K : Ideal A}

/-- Reduction of a completed square by any ideal containing a power of the
ideal of completion yields a pushout of the four quotients. -/
theorem IsCompleteSquare.residuePushout_of_le_radical (hs : IsCompleteSquare K h)
    (hi : J.map i ≤ I) (hI : K ≤ I.radical) : ResiduePushout h hi := by
  have he : IsCompleteExtension i K (squareLinear h) := hs
  exact (isIso_reduction_squareLinear_iff_quotient_pushout h hi).mp
    ((he.of_le_radical hI).isIso_reduction (by rw [Ideal.mk_ker]))

/-- The ordinary special fibre of a completed square. -/
theorem IsCompleteSquare.residuePushout (hs : IsCompleteSquare I h)
    (hi : J.map i ≤ I) : ResiduePushout h hi :=
  hs.residuePushout_of_le_radical hi Ideal.le_radical

/-- Simultaneous reduction by the same power of both ideals. -/
theorem IsCompleteSquare.residuePushout_pow (hs : IsCompleteSquare I h)
    (hi : J.map i ≤ I) (n : ℕ) :
    ResiduePushout h (show (J ^ n).map i ≤ I ^ n from by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hi n) :=
  hs.residuePushout_of_le_radical _ (fun _ hx ↦ ⟨n, Ideal.pow_mem_pow hx n⟩)

end TauCeti

namespace TauCeti.Prism.Hom

open DerivedDeRham

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : R)) ⊔ P₀.ideal)

/-- When the special fibre of the source is flat over the original base
special fibre, the two square conditions are equivalent. -/
theorem isCompleteSquare_iff_residuePushout (d : P₀.Orientation)
    (hR : P₀.IsTransversal) (hS : Q₀.IsTransversal) (hP : P.IsTransversal)
    (hQ : Q.IsTransversal)
    (hf : Module.Flat (R ⧸ J) (viaRing (Ideal.quotientMap I i.toRingHom
      (Ideal.map_le_iff_le_comap.mp i.map_completionIdeal.le)))) :
    IsCompleteSquare I h ↔ ResiduePushout h i.map_completionIdeal.le :=
  ⟨fun hs ↦ hs.residuePushout i.map_completionIdeal.le,
    fun hp ↦ f.isCompleteSquare_of_residue_pushout d hR hS hP hQ hp hf⟩

/-- Base change preserves complete faithful flatness across a completed
square when the new edge joins transversal prisms. -/
theorem isCompletelyFaithfullyFlatModule_of_completeSquare (d : P.Orientation)
    (hP : P.IsTransversal) (hQ : Q.IsTransversal) (hs : IsCompleteSquare I h)
    (hk : IsCompletelyFaithfullyFlatModule R J (viaRing k.toRingHom)) :
    IsCompletelyFaithfullyFlatModule A I (viaRing f.toRingHom) :=
  f.isCompletelyFaithfullyFlatModule_of_base d hP hQ
    (hs.residuePushout i.map_completionIdeal.le) hk

end TauCeti.Prism.Hom
