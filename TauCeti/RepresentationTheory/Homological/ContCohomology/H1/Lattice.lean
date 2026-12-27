/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Continuous degree one on a finite free p-adic lattice

With trivial coefficients in a Hausdorff topological module, every continuous
crossed homomorphism on a finite product of copies of the p-adic integers is
recovered by linear interpolation from its values on the coordinate vectors.
The argument only needs density of the integer scalars.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

variable {R ι M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Fintype ι] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M]
  [DistribMulAction (Multiplicative (ι → R)) M]
  (ht : ∀ (g : Multiplicative (ι → R)) (m : M), g • m = m)

/-- Interpolate a family of coefficients by a continuous crossed homomorphism. -/
def latticeCocycle (a : ι → M) : Z1 (Multiplicative (ι → R)) M :=
  ⟨fun g ↦ ∑ i, g.toAdd i • a i, mem_Z1_iff.mpr ⟨by
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_toAdd).smul continuous_const, by
    intro g h
    simp only [ht, toAdd_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_comm]⟩⟩

omit [IsTopologicalRing R] in
@[simp]
theorem latticeCocycle_apply (a : ι → M) (g : Multiplicative (ι → R)) :
    (latticeCocycle ht a).val g = ∑ i, g.toAdd i • a i := (rfl)

variable [DecidableEq ι]

omit [IsTopologicalRing R] in
theorem latticeCocycle_single (a : ι → M) (i : ι) :
    (latticeCocycle ht a).val (ofAdd (Pi.single i 1)) = a i := by
  simp

variable [T2Space M]

include ht in
theorem lattice_interpolate (hd : DenseRange (Int.cast : ℤ → R))
    (z : Z1 (Multiplicative (ι → R)) M) :
    latticeCocycle ht (fun i ↦ z.val (ofAdd (Pi.single i 1))) = z := by
  let F : (ι → R) →+ M := AddMonoidHom.mk' (fun v ↦ z.val (ofAdd v)) (by
    intro v w
    change z.val (ofAdd v * ofAdd w) = _
    rw [(mem_Z1_iff.mp z.property).2, ht, add_comm])
  have hc : Continuous F := (mem_Z1_iff.mp z.property).1.comp continuous_ofAdd
  have hlin (v : ι → R) : (fun r : R ↦ r • F v) = fun r ↦ F (r • v) := by
    apply hd.equalizer (continuous_id.smul continuous_const)
      (hc.comp (continuous_id.smul continuous_const))
    funext n
    change (n : R) • F v = F ((n : R) • v)
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  apply Subtype.ext
  funext g
  change ∑ i, g.toAdd i • F (Pi.single i 1) = F g.toAdd
  simp_rw [fun i ↦ congrFun (hlin (Pi.single i 1)) (g.toAdd i)]
  rw [← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Restriction to the coordinate vectors identifies cocycles with tuples. -/
def latticeZ1Equiv (hd : DenseRange (Int.cast : ℤ → R)) :
    Z1 (Multiplicative (ι → R)) M ≃+ (ι → M) where
  toFun z i := z.val (ofAdd (Pi.single i 1))
  invFun := latticeCocycle ht
  left_inv := lattice_interpolate ht hd
  right_inv a := funext (latticeCocycle_single ht a)
  map_add' _ _ := rfl

variable [ContinuousSMul (Multiplicative (ι → R)) M]

/-- With trivial action, evaluation on the basis gives all of continuous degree one. -/
def latticeH1Equiv (hd : DenseRange (Int.cast : ℤ → R)) :
    H1 (Multiplicative (ι → R)) M ≃+ (ι → M) :=
  (H1EquivOfSmulEqSelf ht).trans
    ((Z1EquivOfSmulEqSelf ht).symm.trans (latticeZ1Equiv ht hd))

@[simp]
theorem latticeH1Equiv_mk (hd : DenseRange (Int.cast : ℤ → R))
    (z : Z1 (Multiplicative (ι → R)) M) (i : ι) :
    latticeH1Equiv ht hd z i = z.val (ofAdd (Pi.single i 1)) := by
  rw [latticeH1Equiv, AddEquiv.trans_apply, H1EquivOfSmulEqSelf_mk,
    AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

@[simp]
theorem latticeH1Equiv_symm_apply (hd : DenseRange (Int.cast : ℤ → R)) (a : ι → M) :
    (latticeH1Equiv ht hd).symm a =
      (latticeCocycle ht a : H1 (Multiplicative (ι → R)) M) := by
  apply (latticeH1Equiv ht hd).injective
  ext i
  rw [AddEquiv.apply_symm_apply, latticeH1Equiv_mk, latticeCocycle_single]

/-- The continuous first cohomology of a finite free p-adic lattice with trivial action. -/
abbrev padicLatticeH1Equiv {p : ℕ} [Fact p.Prime] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]
    [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
    [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
    (h : ∀ (g : Multiplicative (ι → ℤ_[p])) (m : M), g • m = m) :
    H1 (Multiplicative (ι → ℤ_[p])) M ≃+ (ι → M) :=
  latticeH1Equiv h PadicInt.denseRange_intCast

end TauCeti.ContCohomology
