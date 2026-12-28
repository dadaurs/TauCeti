/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFTensor
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleUnit

/-!
# Symmetric monoidal realization of finite free BKF modules in de Rham lattice pairs

The unit and tensor isomorphisms are the canonical isomorphisms of integral
étale realizations. The identifications of lattices let us lift these isomorphisms
and verify coherence on the underlying étale modules.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct
open Ideal (span)

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})

/-- The unit of the de Rham lattice-pair realization, in the canonical invariant basis. -/
def bkfPairUnitIso :
    𝟙_ (BDeRhamLatticePair p R) ≅ (bkfPairFunctor hε hker).obj (𝟙_ _) := by
  let f := algebraMap (PreTilt R p) k
  let j := xiTildeWittMap p f hε
  let hj := xiTildeWittMap_frobenius p f hε
  let e := etaleRealizationUnitEquiv (ϖ := (p : WittVector p (PreTilt R p))) j hj
  let X := 𝟙_ (BDeRhamLatticePair p R)
  let Y := (bkfPairFunctor hε hker).obj (𝟙_ _)
  refine LatticePair.isoMk (X := X) (Y := Y) e ?_
  refine LatticePair.baseChange_mem_lattice_iff_of_map_eq (X := X) (Y := Y) e ?_
  unfold X
  rw [LatticePair.lattice_tensorUnit, Submodule.map_span, Set.image_singleton,
    LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul]
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  have : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  exact (etaleComparisonLattice_tensorUnit f (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants).symm

@[simp]
theorem bkfPairUnitIso_hom_hom :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    (bkfPairUnitIso hε hker).hom.hom =
      (etaleRealizationUnitEquiv (ϖ := (p : WittVector p (PreTilt R p))) j hj).toLinearMap := by
  intro f j hj
  unfold bkfPairUnitIso
  exact LatticePair.isoMk_hom_hom _ _

end TauCeti.Perfectoid
