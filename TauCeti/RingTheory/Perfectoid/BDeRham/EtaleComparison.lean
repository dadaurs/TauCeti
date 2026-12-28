/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleLattice
public import TauCeti.RingTheory.Perfectoid.BDeRham.Ainf
public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# The de Rham lattice of a finite free BKF module

For a valuation subring of an algebraically closed field of characteristic zero,
use the cyclotomic parameter to transport the integral de Rham realization to
the scalar extension of the étale realization. The resulting lattice is free
and spans the ambient de Rham vector space.
-/

public section

noncomputable section

open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct
open Ideal (span)

universe u

namespace TauCeti.Perfectoid

open CategoryTheory BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (M : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))) [Module.Free (WittVector p (PreTilt R p)) M.carrier]

/-- The cyclotomic period μ becomes a unit over the de Rham period field. -/
theorem isUnit_mu_deRham (h : RingHom.ker (WittVector.fontaineTheta R p) =
    span {xi p ε}) :
    IsUnit (algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) (mu p ε)) := by
  rw [BDeRham.algebraMap_ainf_apply]
  exact PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h
    (TauCeti.maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R)

omit [CharZero C] [IsAlgClosed C] in
/-- The de Rham algebra structure on the constants factors through integral Witt vectors. -/
theorem deRham_comp_constants :
    algebraMap ℤ_[p] (BDeRham R p) = (algebraMap (WittVector p (PreTilt R p))
      (BDeRham R p)).comp (padicConstants p (PreTilt R p)) := by
  rw [← algebraMap_eq_padicConstants]
  rfl

/-- The image of the integral de Rham realization inside the étale realization
tensored with the de Rham period field. -/
@[expose] def bDeRhamEtaleLattice :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    Submodule (BDeRhamPlus R p) (BDeRham R p ⊗[ℤ_[p]] (etaleRealization j hj).obj M) :=
  letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
  haveI : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  haveI := TauCeti.bDeRham_isFractionRing p C R
  etaleComparisonLattice (algebraMap (PreTilt R p) k) (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants

instance isFullLattice_bDeRhamEtaleLattice :
    (bDeRhamEtaleLattice hε hker M).IsFullLattice (BDeRham R p) :=
  letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
  haveI : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  haveI := TauCeti.bDeRham_isFractionRing p C R
  isFullLattice_etaleComparisonLattice (algebraMap (PreTilt R p) k) (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants

instance free_bDeRhamEtaleLattice :
    Module.Free (BDeRhamPlus R p) (bDeRhamEtaleLattice hε hker M) :=
  letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
  haveI : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  haveI := TauCeti.bDeRham_isFractionRing p C R
  free_etaleComparisonLattice (algebraMap (PreTilt R p) k) (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants

/-- The full de Rham lattice is the original BKF module tensored with the integral
de Rham period ring. -/
def bDeRhamEtaleLatticeEquiv :
    letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
    (BDeRhamPlus R p ⊗[WittVector p (PreTilt R p)] M.carrier) ≃ₗ[BDeRhamPlus R p]
      bDeRhamEtaleLattice hε hker M :=
  letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
  haveI : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  haveI := TauCeti.bDeRham_isFractionRing p C R
  etaleComparisonLatticeEquiv (algebraMap (PreTilt R p) k) (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants

/-- A BKF morphism induces a lattice-preserving map on the de Rham realization. -/
theorem bDeRhamEtaleLattice_map
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))} [Module.Free (WittVector p (PreTilt R p)) N.carrier]
    (u : M ⟶ N) :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    ∀ x ∈ bDeRhamEtaleLattice hε hker M,
      ((etaleRealization j hj).map u).hom.baseChange (BDeRham R p) x ∈
        bDeRhamEtaleLattice hε hker N :=
  letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
  haveI : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  etaleComparisonLattice_map (algebraMap (PreTilt R p) k) (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants u

end TauCeti.Perfectoid
