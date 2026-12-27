/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFaithfulReductions
public import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion
import TauCeti.Algebra.Module.Torsion.PrimaryComponent

/-!
# Complete flatness at each finite level

In the situation of Bhatt–Scholze, Proposition 12.8 (4), complete
faithful flatness supplies all the reduction squares used to test
vanishing. No flatness of the underlying ring map is needed.
-/

public noncomputable section

open Ideal TensorProduct

universe u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} {M : ModuleCat.{u} A}

/-- Complete flatness is preserved by thickening the special fibre. -/
theorem IsCompletelyFlatModule.pow (h : IsCompletelyFlatModule A I M) (n : ℕ) :
    IsCompletelyFlatModule A (I ^ n) M := by
  apply isCompletelyFlatModule_iff_forall_isTorsionBySet.mpr
  intro N hN m hm
  exact h.isZero_Tor_of_primaryComponent_eq_top
    (I.primaryComponent_eq_top_of_le_annihilator (n := n)
      ((Module.isTorsionBySet_iff_subset_annihilator _ _).mp hN)) hm

end TauCeti.DerivedDeRham

namespace TauCeti.Prismatic.Nygaard

open TauCeti.DerivedDeRham

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
  {f : A →+* B}

/-- The family of faithful reductions used in the separated image criterion. -/
def FaithfulReduction.of_complete (h : IsCompletelyFaithfullyFlatModule A I
    ((ModuleCat.restrictScalars f).obj (.of B B))) (he : I.map f = J) (m : ℕ) :
    FaithfulReduction f (I ^ m) (J ^ m) := by
  subst J
  let _ := f.toAlgebra
  have h' : IsCompletelyFaithfullyFlatModule A I (.of A B) := h
  have hf := isCompletelyFaithfullyFlatModule_iff.mp h'
  have : Module.FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] B) := hf.2
  exact FaithfulReduction.powers (B := B) I
    (fun n ↦ (isCompletelyFlatModule_iff.mp (hf.1.pow n)).2) m

end TauCeti.Prismatic.Nygaard
