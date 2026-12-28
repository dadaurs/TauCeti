/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleBaseChange
public import TauCeti.Algebra.Module.Lattice.StandardLattice
import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# The lattice of a finite free Breuil–Kisin–Fargues module

Let A be an algebra over the integral Witt ring and B its total quotient ring.
If μ is a unit in B, the étale comparison transports the standard lattice over A
to a full lattice in the scalar extension of the étale realization. It is canonically
isomorphic to base change of the original module to A.
-/

public section

noncomputable section

open scoped TensorProduct

universe u

namespace TauCeti.Perfectoid

open CategoryTheory BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]
  (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra (WittVector p S) A] [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
  [IsScalarTower (WittVector p S) A B] [IsFractionRing A B]
  (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
  (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S))

/-- The lattice obtained by transporting the original module along the comparison. -/
def etaleComparisonLattice :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    Submodule A (B ⊗[ℤ_[p]] (etaleRealization j hj).obj M) :=
  (standardLattice (WittVector p S) A B M.carrier).map
    ((etaleComparisonBaseChange f hf v hv hε M B hB hc).toLinearMap.restrictScalars A)

instance isFullLattice_etaleComparisonLattice :
    (etaleComparisonLattice f hf v hv hε M A B hB hc).IsFullLattice B := by
  unfold etaleComparisonLattice
  infer_instance

/-- The transported lattice is the scalar extension of the original BKF module. -/
def etaleComparisonLatticeEquiv :
    (A ⊗[WittVector p S] M.carrier) ≃ₗ[A]
      etaleComparisonLattice f hf v hv hε M A B hB hc :=
  let e := etaleComparisonBaseChange f hf v hv hε M B hB hc
  (isBaseChange_toStandardLattice (L := WittVector p S) (A := A) (B := B)
    (D := M.carrier)).equiv.trans
    (Submodule.equivMapOfInjective (e.toLinearMap.restrictScalars A) e.injective _)

instance free_etaleComparisonLattice :
    Module.Free A (etaleComparisonLattice f hf v hv hε M A B hB hc) :=
  Module.Free.of_equiv (etaleComparisonLatticeEquiv f hf v hv hε M A B hB hc)

omit [IsFractionRing A B] in
/-- The map on realizations transports the comparison lattice into the target lattice. -/
theorem etaleComparisonLattice_map
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)} [Module.Free (WittVector p S) N.carrier] (u : M ⟶ N) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    ∀ x ∈ etaleComparisonLattice f hf v hv hε M A B hB hc,
      ((etaleRealization j hj).map u).hom.baseChange B x ∈
        etaleComparisonLattice f hf v hv hε N A B hB hc := by
  intro j hj x hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨u.hom.hom.hom.baseChange B y, ?_,
    etaleComparisonBaseChange_naturality f hf v hv hε M u B hB hc y⟩
  rw [standardLattice_eq_span] at hy
  refine (Submodule.span_le (p := (standardLattice (WittVector p S) A B N.carrier).comap
    ((u.hom.hom.hom.baseChange B).restrictScalars A))).2 ?_ hy
  rintro _ ⟨m, rfl⟩
  change u.hom.hom.hom.baseChange B ((1 : B) ⊗ₜ[WittVector p S] m) ∈
    standardLattice (WittVector p S) A B N.carrier
  rw [LinearMap.baseChange_tmul]
  exact one_tmul_mem_standardLattice _ _ _ _

/-- Lattice preservation forces the entries of the μ-localized map to be integral
after specialization. The original and étale bases need not coincide. -/
theorem mem_range_of_etaleComparisonLattice_map [IsDomain A]
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)} [Module.Free (WittVector p S) N.carrier]
    {ι : Type*} [Fintype ι] (m : M.carrier) (d : Module.Basis ι (WittVector p S) N.carrier)
    (z : ι → Localization.Away (mu p ε)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
    ∀ w : (etaleRealization j hj).obj M ⟶ (etaleRealization j hj).obj N,
      (∀ x ∈ etaleComparisonLattice f hf v hv hε M A B hB hc,
        w.hom.baseChange B x ∈ etaleComparisonLattice f hf v hv hε N A B hB hc) →
      (ModuleCat.extendScalars (a.comp (padicConstants p S))).map w
        (muEtaleEquiv f hf v hv hε M (ModuleCat.ExtendScalars.oneTmul a M.carrier m)) =
        ∑ i, z i • muEtaleEquiv f hf v hv hε N (ModuleCat.ExtendScalars.oneTmul a N.carrier (d i)) →
      ∀ i, q (z i) ∈ Set.range (algebraMap A B) := by
  intro j hj a q w hw h i
  let e := etaleComparisonBaseChange f hf v hv hε M B hB hc
  let e' := etaleComparisonBaseChange f hf v hv hε N B hB hc
  have hx := hw (e (1 ⊗ₜ[WittVector p S] m))
    ⟨_, one_tmul_mem_standardLattice _ _ _ m, rfl⟩
  obtain ⟨y, hy, he⟩ := hx
  have hy' : y = ∑ l, q (z l) • d.baseChange B l := by
    apply e'.injective
    simp only [Module.Basis.baseChange_apply]
    exact he.trans (etaleComparisonBaseChange_sum f hf v hv hε M B hB hc m d z w h)
  rw [standardLattice_eq_span_baseChange A B d] at hy
  have : IsDomain B := IsFractionRing.isDomain A
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective A B)
  have hi := ((d.baseChange B).mem_span_iff_repr_mem A y).mp hy i
  rw [hy', congrFun ((d.baseChange B).repr_sum_self (fun l ↦ q (z l))) i] at hi
  exact hi

/-- The identification of the comparison lattice with integral base change
intertwines the original and realized maps. -/
theorem etaleComparisonLatticeEquiv_naturality
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)} [Module.Free (WittVector p S) N.carrier] (u : M ⟶ N) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    ∀ x, (etaleComparisonLatticeEquiv f hf v hv hε N A B hB hc
        (u.hom.hom.hom.baseChange A x)).val =
      ((etaleRealization j hj).map u).hom.baseChange B
        (etaleComparisonLatticeEquiv f hf v hv hε M A B hB hc x).val := by
  intro j hj x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, hx, hy]
  | tmul a m =>
    rw [LinearMap.baseChange_tmul]
    change etaleComparisonBaseChange f hf v hv hε N B hB hc
      (a • (toStandardLattice (WittVector p S) A B (u.hom.hom.hom m)).val) =
      ((etaleRealization j hj).map u).hom.baseChange B
        (etaleComparisonBaseChange f hf v hv hε M B hB hc
          (a • (toStandardLattice (WittVector p S) A B m).val))
    rw [coe_toStandardLattice, coe_toStandardLattice, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    simpa only [LinearMap.baseChange_tmul] using
      etaleComparisonBaseChange_naturality f hf v hv hε M u B hB hc
        (algebraMap A B a ⊗ₜ[WittVector p S] m)

omit [IsFractionRing A B] in
/-- For a generating family whose comparison images are pure tensors up to
scalars, the images of the periods generate the entire comparison lattice. -/
theorem etaleComparisonLattice_eq_span_range {ι : Type*} (m : ι → M.carrier)
    (hm : Submodule.span (WittVector p S) (Set.range m) = ⊤)
    (z : ι → Localization.Away (mu p ε)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
    ∀ t : ι → (etaleRealization j hj).obj M,
      (∀ i, muEtaleEquiv f hf v hv hε M (ModuleCat.ExtendScalars.oneTmul a M.carrier (m i)) =
        z i • ModuleCat.ExtendScalars.oneTmul (a.comp (padicConstants p S))
          ((etaleRealization j hj).obj M) (t i)) →
      etaleComparisonLattice f hf v hv hε M A B hB hc =
        Submodule.span A (Set.range fun i ↦ q (z i) ⊗ₜ[ℤ_[p]] t i) := by
  intro j hj a q t ht
  unfold etaleComparisonLattice
  rw [standardLattice_eq_span_image A B hm, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  refine congrArg (fun g ↦ Submodule.span A (Set.range g)) (funext fun i ↦ ?_)
  exact etaleComparisonBaseChange_tmul f hf v hv hε M B hB hc (m i) (z i) (t i) (ht i)

end TauCeti.Perfectoid
