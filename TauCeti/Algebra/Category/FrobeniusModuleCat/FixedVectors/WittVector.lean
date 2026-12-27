/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Equivalence
public import TauCeti.RingTheory.WittVector.ArtinSchreier.Invariants
public import TauCeti.RingTheory.WittVector.ResidueField

public import TauCeti.RingTheory.WittVector.Complete

/-!
# Integral Witt Frobenius descent

For an algebraically closed field `k` of characteristic `p`, extension of scalars
from the `p`-adic integers to `W(k)` and taking Witt Frobenius invariants give an
equivalence on finite modules, including those with `p`-power torsion.

## References

* Bhatt, Morrow and Scholze, _Integral p-adic Hodge theory_, Lemma 4.26.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace TauCeti.FrobeniusModuleCat

open TauCeti.WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]

/-- Integral Frobenius descent along the canonical inclusion of the `p`-adic integers. -/
@[expose] def wittVectorDescent :
    (ModuleCat.isFG.{u} ℤ_[p]).FullSubcategory ≌
      (isFG (_root_.WittVector.frobeniusEquiv p k).toRingHom).FullSubcategory := by
  have hflat : (padicConstants p k).FaithfullyFlat := by
    let := (padicConstants p k).toAlgebra
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr faithfullyFlat_padicConstants
  refine finiteDescent (padicConstants p k) (φ := (_root_.WittVector.frobeniusEquiv p k).toRingHom)
    frobenius_padicConstants
    (IsNoetherian.noetherian _) (p := p) (f := 1) one_ne_zero ?_
    padicConstants_injective (fun _ h ↦ frobenius_eq_self_iff.mp h) hflat
  intro x
  rw [pow_one]
  exact _root_.WittVector.residue_frobenius x

end TauCeti.FrobeniusModuleCat
