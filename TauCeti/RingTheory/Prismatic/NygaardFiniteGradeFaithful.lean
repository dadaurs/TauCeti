/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionPushout
public import TauCeti.RingTheory.Flat.CompletelyFlat
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Faithful flatness on the residue square

The ordinary ring pushout transports faithful flatness to the other side of
the square. Separately, the criterion for complete faithful flatness of a
ring map splits into Tor vanishing and faithful flatness of the quotient map.
-/

public noncomputable section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

open DerivedDeRham

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {k : R →+* S} {f : A →+* B} {j : S →+* B}

/-- Transport faithful flatness of one edge along a pushout of rings. -/
theorem faithfullyFlat_viaRing_of_pushout
    (hp : IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom k)
      (CommRingCat.ofHom f) (CommRingCat.ofHom j))
    (hf : Module.FaithfullyFlat R (viaRing k)) :
    Module.FaithfullyFlat A (viaRing f) := by
  have h : f.comp i = j.comp k := congrArg CommRingCat.Hom.hom hp.w
  let _ : Algebra R A := i.toAlgebra
  have := isIso_squareLinear_of_pushout h hp
  let e := asIso (((ModuleCat.extendRestrictScalarsAdj i).homEquiv _ _).symm (squareLinear h))
  exact Module.FaithfullyFlat.of_linearEquiv A (A ⊗[R] viaRing k) e.toLinearEquiv.symm

/-- The tensor reduction and the quotient map have equivalent faithful flatness tests. -/
theorem faithfullyFlat_reduction_iff_quotientMap (f : A →+* B) (I : Ideal A) :
    Module.FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] viaRing f) ↔
      Module.FaithfullyFlat (A ⧸ I)
        (viaRing (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) := by
  let q := Ideal.Quotient.mk I
  let r := Ideal.Quotient.mk (I.map f)
  let g := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  have h : g.comp q = r.comp f := by ext x; rfl
  have := isIso_squareLinear_of_pushout h (by
    let _ : Algebra A B := f.toAlgebra
    exact CommRingCat.isPushout_iff_isPushout.mpr (quotient_map_isPushout B I).symm)
  let e := asIso (((ModuleCat.extendRestrictScalarsAdj q).homEquiv _ _).symm (squareLinear h))
  constructor
  · intro hf
    exact @Module.FaithfullyFlat.of_linearEquiv _ _ _ _ _ _ _ _ hf e.toLinearEquiv.symm
  · intro hf
    exact Module.FaithfullyFlat.of_linearEquiv _ (viaRing g) e.toLinearEquiv

/-- The higher Tor condition and faithful flatness of the ordinary residue map
together characterize complete faithful flatness. -/
theorem isCompletelyFaithfullyFlatModule_viaRing_iff (f : A →+* B) (I : Ideal A) :
    IsCompletelyFaithfullyFlatModule A I (viaRing f) ↔
      (∀ n : ℕ, 0 < n → Limits.IsZero (((Tor (ModuleCat.{u} A) n).obj (viaRing f)).obj
        (viaRing (Ideal.Quotient.mk I)))) ∧
      Module.FaithfullyFlat (A ⧸ I)
        (viaRing (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) := by
  rw [isCompletelyFaithfullyFlatModule_iff, isCompletelyFlatModule_iff,
    ← faithfullyFlat_reduction_iff_quotientMap]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨ht, hf⟩
    exact ⟨⟨ht, hf.toFlat⟩, hf⟩

end TauCeti
