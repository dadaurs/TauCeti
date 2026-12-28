/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteGradeFaithful
public import TauCeti.RingTheory.Prismatic.NygaardResidueSquare

/-!
# Complete faithful flatness for a square of transversal prisms

For the detection argument of Bhatt–Scholze, Proposition 12.8 (4), it
suffices to know faithful flatness of the change of base on the special
fibre and the ordinary pushout square there. Transversality gives the Tor
vanishing on the edge where detection is applied.
-/

public noncomputable section

open CategoryTheory Ideal

universe u

namespace TauCeti

open DerivedDeRham

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {k : R →+* S} {f : A →+* B} {j : S →+* B}
  {h : f.comp i = j.comp k} {J : Ideal R} {I : Ideal A} {hi : J.map i ≤ I}

/-- A residue pushout transports complete faithful flatness provided the
new edge has discrete derived reduction. -/
theorem ResiduePushout.isCompletelyFaithfullyFlatModule (hp : ResiduePushout h hi)
    (hk : Module.FaithfullyFlat (R ⧸ J)
      (viaRing (Ideal.quotientMap (J.map k) k Ideal.le_comap_map)))
    (ht : ∀ n : ℕ, 0 < n → Limits.IsZero (((Tor (ModuleCat.{u} A) n).obj (viaRing f)).obj
      (viaRing (Ideal.Quotient.mk I)))) :
    IsCompletelyFaithfullyFlatModule A I (viaRing f) :=
  (isCompletelyFaithfullyFlatModule_viaRing_iff f I).mpr
    ⟨ht, faithfullyFlat_viaRing_of_pushout hp hk⟩

end TauCeti

namespace TauCeti.Prism.Hom

open DerivedDeRham

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}
  (d : P.Orientation) (hP : P.IsTransversal) (hQ : Q.IsTransversal)

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : R)) ⊔ P₀.ideal)

include d hP hQ in
/-- Between transversal prisms it is enough to test faithful flatness
on the ordinary special fibre. -/
theorem isCompletelyFaithfullyFlatModule_iff_reduction :
    IsCompletelyFaithfullyFlatModule A I (viaRing f.toRingHom) ↔
      Module.FaithfullyFlat (A ⧸ I)
        (viaRing (Ideal.quotientMap (Ideal.map f.toRingHom I) f.toRingHom Ideal.le_comap_map)) :=
  (isCompletelyFaithfullyFlatModule_viaRing_iff _ _).trans
    (and_iff_right (f.tor_reduction d hP hQ))

include d hP hQ in
/-- The faithful-flatness input to detection is inherited from the
base residue rings via the residue pushout. -/
theorem isCompletelyFaithfullyFlatModule_of_residue_pushout
    (hp : ResiduePushout h i.map_completionIdeal.le)
    (hk : Module.FaithfullyFlat (R ⧸ J)
      (viaRing (Ideal.quotientMap (Ideal.map k.toRingHom J) k.toRingHom Ideal.le_comap_map))) :
    IsCompletelyFaithfullyFlatModule A I (viaRing f.toRingHom) :=
  hp.isCompletelyFaithfullyFlatModule hk (f.tor_reduction d hP hQ)

include d hP hQ in
/-- In particular, the original base change can already be given as
a completely faithfully flat map. -/
theorem isCompletelyFaithfullyFlatModule_of_base
    (hp : ResiduePushout h i.map_completionIdeal.le)
    (hk : IsCompletelyFaithfullyFlatModule R J (viaRing k.toRingHom)) :
    IsCompletelyFaithfullyFlatModule A I (viaRing f.toRingHom) :=
  f.isCompletelyFaithfullyFlatModule_of_residue_pushout d hP hQ hp
    ((isCompletelyFaithfullyFlatModule_viaRing_iff _ _).mp hk).2

end TauCeti.Prism.Hom
