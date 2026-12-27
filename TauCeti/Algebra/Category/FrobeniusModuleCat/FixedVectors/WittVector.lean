/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Equivalence
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Tensor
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

private theorem padicConstants_faithfullyFlat : (padicConstants p k).FaithfullyFlat := by
  let := (padicConstants p k).toAlgebra
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr faithfullyFlat_padicConstants

private theorem residue_wittFrobenius (x : WittVector p k) :
    residue (WittVector p k) ((_root_.WittVector.frobeniusEquiv p k).toRingHom x) =
      residue (WittVector p k) x ^ p ^ 1 := by
  rw [pow_one]
  exact _root_.WittVector.residue_frobenius x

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

open MonoidalCategory
open scoped TensorProduct

variable (X Y : FrobeniusModuleCat (_root_.WittVector.frobeniusEquiv p k).toRingHom)
  [Module.Finite (WittVector p k) X.carrier] [Module.Finite (WittVector p k) Y.carrier]

/-- The canonical map from scalar extension of the fixed vectors is invertible,
without a freeness hypothesis on the Witt module. -/
theorem isIso_wittFixedVectorsComparison :
    IsIso (X.fixedVectorsComparison (padicConstants p k) frobenius_padicConstants) :=
  X.isIso_fixedVectorsComparison_of_finite (IsNoetherian.noetherian _) one_ne_zero
    (residue_wittFrobenius p k) frobenius_padicConstants padicConstants_injective
    (fun _ h ↦ frobenius_eq_self_iff.mp h)

/-- The functor of Witt Frobenius invariants preserves and reflects freeness
on finite modules. -/
theorem free_wittFixedVectors_iff :
    Module.Free ℤ_[p] ((fixedVectors (padicConstants p k) frobenius_padicConstants).obj X) ↔
      Module.Free (WittVector p k) X.carrier := by
  constructor
  · intro h
    have := isIso_wittFixedVectorsComparison p k X
    exact Module.Free.of_equiv (asIso
      (X.fixedVectorsComparison (padicConstants p k) frobenius_padicConstants)).toLinearEquiv
  · intro h
    exact X.free_fixedVectors (IsNoetherian.noetherian _) one_ne_zero (residue_wittFrobenius p k)
      frobenius_padicConstants padicConstants_injective (fun _ h ↦ frobenius_eq_self_iff.mp h)

/-- Witt Frobenius invariants commute with tensor products of finite modules,
including torsion modules. -/
theorem isIso_wittFixedVectorsTensor :
    IsIso (fixedVectorsTensor (padicConstants p k) frobenius_padicConstants X Y) := by
  let F := fixedVectors (padicConstants p k) frobenius_padicConstants
  have hfin (Z : FrobeniusModuleCat (_root_.WittVector.frobeniusEquiv p k).toRingHom)
      [Module.Finite (WittVector p k) Z.carrier] : Module.Finite ℤ_[p] (F.obj Z) :=
    Z.finite_fixedVectors_of_finite (IsNoetherian.noetherian _) one_ne_zero
      (residue_wittFrobenius p k) frobenius_padicConstants padicConstants_injective
      (fun _ h ↦ frobenius_eq_self_iff.mp h)
  have h (Z : FrobeniusModuleCat (_root_.WittVector.frobeniusEquiv p k).toRingHom)
      [Module.Finite (WittVector p k) Z.carrier] :
      IsIso ((constantCounit (padicConstants p k) frobenius_padicConstants).app Z) :=
    isIso_constantCounit_app _ _ (IsNoetherian.noetherian _) one_ne_zero
      (residue_wittFrobenius p k) padicConstants_injective (fun _ h ↦ frobenius_eq_self_iff.mp h) Z
  have hx := h X
  have hy := h Y
  have := isIso_constantUnit_app (φ := (_root_.WittVector.frobeniusEquiv p k).toRingHom)
    (padicConstants p k) frobenius_padicConstants
    (IsNoetherian.noetherian _) one_ne_zero (residue_wittFrobenius p k) padicConstants_injective
    (fun _ h ↦ frobenius_eq_self_iff.mp h) (padicConstants_faithfullyFlat p k)
    (ModuleCat.of ℤ_[p] (F.obj X ⊗[ℤ_[p]] F.obj Y))
  exact @isIso_fixedVectorsTensor _ _ _ _ _ (padicConstants p k) frobenius_padicConstants
    X Y hx hy this

end TauCeti.FrobeniusModuleCat
