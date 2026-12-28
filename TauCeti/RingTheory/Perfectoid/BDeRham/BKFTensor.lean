/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFPair
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleTensorLattice
public import TauCeti.Algebra.Category.LatticePair.Monoidal

/-!
# Tensor products of the de Rham lattice pairs of BKF modules

The integral tensor map on étale realizations identifies the product of
the two de Rham lattices with the lattice of the BKF tensor product.
This gives an isomorphism in the category of lattice pairs.
-/

public section

noncomputable section

open CategoryTheory
open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct MonoidalCategory
open Ideal (span)
open TensorProduct.AlgebraTensorModule

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

section Lattice

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))) [Module.Free (WittVector p (PreTilt R p)) M.carrier]
  [Module.Free (WittVector p (PreTilt R p)) N.carrier]

/-- The étale tensor comparison maps the product of the de Rham lattices onto
the de Rham lattice of the tensor product. -/
theorem bDeRhamEtaleLattice_tensor :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let T := etaleRealization j hj
    (Submodule.map₂ ((tmulBaseChange ℤ_[p] (BDeRham R p) (T.obj M) (T.obj N)).restrictScalars₁₂
      (BDeRhamPlus R p) (BDeRhamPlus R p)) (bDeRhamEtaleLattice hε hker M)
        (bDeRhamEtaleLattice hε hker N)).map
        (((etaleRealizationTensorIso j hj M N).hom.hom.baseChange (BDeRham R p)).restrictScalars
          (BDeRhamPlus R p)) = bDeRhamEtaleLattice hε hker (M ⊗ N) := by
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  have : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  exact etaleComparisonLattice_tensor (algebraMap (PreTilt R p) k) (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M N
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants

end Lattice

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))) [Module.Free (WittVector p (PreTilt R p)) M.carrier]
  [Module.Free (WittVector p (PreTilt R p)) N.carrier]

/-- The lattice-pair realization preserves tensor products of finite free BKF modules. -/
def bkfPairTensorIso :
    bkfPair hε hker M ⊗ bkfPair hε hker N ≅ bkfPair hε hker (M ⊗ N) := by
  let f := algebraMap (PreTilt R p) k
  let j := xiTildeWittMap p f hε
  let hj := xiTildeWittMap_frobenius p f hε
  let e := (etaleRealizationTensorIso j hj M N).toLinearEquiv
  refine LatticePair.isoMk (X := bkfPair hε hker M ⊗ bkfPair hε hker N)
    (Y := bkfPair hε hker (M ⊗ N)) e ?_
  refine LatticePair.baseChange_mem_lattice_iff_of_map_eq
    (X := bkfPair hε hker M ⊗ bkfPair hε hker N) (Y := bkfPair hε hker (M ⊗ N)) e ?_
  rw [LatticePair.lattice_tensorObj_eq_map₂]
  exact bDeRhamEtaleLattice_tensor hε hker M N

@[simp]
theorem bkfPairTensorIso_hom_hom :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    (bkfPairTensorIso hε hker M N).hom.hom = (etaleRealizationTensorIso j hj M N).hom.hom := by
  intro f j hj
  unfold bkfPairTensorIso
  exact LatticePair.isoMk_hom_hom _ _

end TauCeti.Perfectoid
