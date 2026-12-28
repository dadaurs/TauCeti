/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleTensorBaseChange
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleLattice
import TauCeti.Algebra.Category.LatticePair.Monoidal

/-!
# The tensor product of comparison lattices

The integral tensor isomorphism on étale realizations carries the product
of the two comparison lattices onto the comparison lattice of the tensor
product. This equality holds over any compatible integral period ring
whose total ring of fractions inverts μ.
-/

public section

noncomputable section

open CategoryTheory TensorProduct.AlgebraTensorModule
open scoped MonoidalCategory TensorProduct

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]
  [Module.Free (WittVector p S) N.carrier]
  (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra (WittVector p S) A] [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
  [IsScalarTower (WittVector p S) A B] [IsFractionRing A B]
  (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
  (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S))

/-- The tensor isomorphism on étale realizations identifies the product lattice
with the lattice of the tensor product. -/
theorem etaleComparisonLattice_tensor :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let T := etaleRealization j hj
    (Submodule.map₂ ((tmulBaseChange ℤ_[p] B (T.obj M) (T.obj N)).restrictScalars₁₂ A A)
      (etaleComparisonLattice f hf v hv hε M A B hB hc)
      (etaleComparisonLattice f hf v hv hε N A B hB hc)).map
        (((etaleRealizationTensorIso j hj M N).hom.hom.baseChange B).restrictScalars A) =
      etaleComparisonLattice f hf v hv hε (M ⊗ N) A B hB hc := by
  intro j hj T
  let R := WittVector p S
  have h : standardLattice R A B (M ⊗ N).carrier =
      Submodule.map₂ ((tmulBaseChange R B M.carrier N.carrier).restrictScalars₁₂ A A)
        (standardLattice R A B M.carrier) (standardLattice R A B N.carrier) := by
    have e := (LatticePair.lattice_standard_tensorObj_standard
      (R := R) (A := A) (B := B) M.carrier N.carrier).symm
    rw [LatticePair.lattice_tensorObj_eq_map₂, LatticePair.lattice_standard,
      LatticePair.lattice_standard] at e
    exact e
  unfold etaleComparisonLattice
  rw [Submodule.map₂_map_map, Submodule.map_map₂, h, Submodule.map_map₂]
  congr 1
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    (etaleComparisonBaseChange_tensor f hf v hv hε M N B hB hc x y).symm

end TauCeti.Perfectoid
