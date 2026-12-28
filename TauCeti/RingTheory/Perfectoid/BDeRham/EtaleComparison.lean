/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleLattice
public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFPeriodCriterion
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

private theorem isUnit_mu_deRham (h : RingHom.ker (WittVector.fontaineTheta R p) =
    span {xi p ε}) :
    IsUnit (algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) (mu p ε)) := by
  rw [BDeRham.algebraMap_ainf_apply]
  exact PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h
    (TauCeti.maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R)

omit [CharZero C] [IsAlgClosed C] in
private theorem deRham_comp_constants :
    algebraMap ℤ_[p] (BDeRham R p) = (algebraMap (WittVector p (PreTilt R p))
      (BDeRham R p)).comp (padicConstants p (PreTilt R p)) := by
  rw [← algebraMap_eq_padicConstants]
  rfl

/-- The image of the integral de Rham realization inside the étale realization
tensored with the de Rham period field. -/
def bDeRhamEtaleLattice :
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

/-- Lattice preservation gives an integral BKF lift of a Witt-specialized
Frobenius morphism. The rank-one hypothesis on the valuation ring enters in the
infinite Witt specialization kernel. -/
theorem exists_etaleModule_map_of_lattice_map
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))} [Module.Free (WittVector p (PreTilt R p)) N.carrier]
    (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
    (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p) :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let T := FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants
    ∀ w : (etaleModule j hj).obj M ⟶ (etaleModule j hj).obj N,
      (∀ x ∈ bDeRhamEtaleLattice hε hker M,
        (T.map w).hom.baseChange (BDeRham R p) x ∈ bDeRhamEtaleLattice hε hker N) →
      ∃ a : M ⟶ N, (etaleModule j hj).map a = w := by
  intro f j hj T w hw
  let b := Module.Free.chooseBasis (WittVector p (PreTilt R p)) M.carrier
  let d := Module.Free.chooseBasis (WittVector p (PreTilt R p)) N.carrier
  have hf : Function.Injective f := IsFractionRing.injective _ _
  apply (exists_etaleModule_map_iff_period hker hR hζ f hf hε b d w).mpr
  intro i l
  let v := ValuationRing.valuation (PreTilt R p) k
  have hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1 :=
    fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm
  obtain ⟨z, hz, he⟩ := exists_muEtaleEquiv_sum f hf v hv hε (M := M) (N := N) (b i) d w
  refine ⟨z l, ?_, ?_⟩
  · erw [ModuleCat.ExtendScalars.basis_apply]
    exact hz l
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  have : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  have := TauCeti.bDeRham_isFractionRing p C R
  have hq : muPeriodMap (ε.untilt_eq_one_of_isPrimitiveRoot hζ) hker 0 =
      IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ (isUnit_mu_deRham hker) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (mu p ε))
    rw [IsLocalization.Away.lift_comp]
    ext a
    rw [RingHom.comp_apply, muPeriodMap_algebraMap, Function.iterate_zero_apply,
      BDeRham.algebraMap_ainf_apply]
  rw [hq]
  exact mem_range_of_etaleComparisonLattice_map f hf v hv hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants
    (N := N) (b i) d z (T.map w) hw he l

/-- Under the integral de Rham comparison the map on lattices is base change of
the BKF morphism over the integral de Rham period ring. -/
theorem bDeRhamEtaleLatticeEquiv_naturality
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))} [Module.Free (WittVector p (PreTilt R p)) N.carrier]
    (u : M ⟶ N) :
    letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    ∀ x, (bDeRhamEtaleLatticeEquiv hε hker N (u.hom.hom.hom.baseChange (BDeRhamPlus R p) x)).val =
      ((etaleRealization j hj).map u).hom.baseChange (BDeRham R p)
        (bDeRhamEtaleLatticeEquiv hε hker M x).val :=
  letI := (TauCeti.toBDeRhamPlus R p).toAlgebra
  haveI : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  haveI := TauCeti.bDeRham_isFractionRing p C R
  etaleComparisonLatticeEquiv_naturality (algebraMap (PreTilt R p) k)
    (IsFractionRing.injective _ _) (ValuationRing.valuation (PreTilt R p) k)
    (fun z ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k z).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants u

/-- Periods of generators in the μ-inverted comparison span the de Rham lattice. -/
theorem bDeRhamEtaleLattice_eq_span_range {ι : Type*} (m : ι → M.carrier)
    (hm : Submodule.span (WittVector p (PreTilt R p)) (Set.range m) = ⊤)
    (z : ι → Localization.Away (mu p ε))
    (q : Localization.Away (mu p ε) →+* BDeRham R p)
    (hq : q.comp (algebraMap _ (Localization.Away (mu p ε))) =
      algebraMap (WittVector p (PreTilt R p)) (BDeRham R p)) :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p (PreTilt R p)) (Localization.Away (mu p ε))
    ∀ t : ι → (etaleRealization j hj).obj M,
      (∀ i, muEtaleEquiv f (IsFractionRing.injective _ _) (ValuationRing.valuation (PreTilt R p) k)
        (fun x ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k x).symm) hε M
        (ModuleCat.ExtendScalars.oneTmul a M.carrier (m i)) =
        z i • ModuleCat.ExtendScalars.oneTmul (a.comp (padicConstants p (PreTilt R p)))
          ((etaleRealization j hj).obj M) (t i)) →
      bDeRhamEtaleLattice hε hker M = Submodule.span (BDeRhamPlus R p)
        (Set.range fun i ↦ q (z i) ⊗ₜ[ℤ_[p]] t i) := by
  intro f j hj a t ht
  let := (TauCeti.toBDeRhamPlus R p).toAlgebra
  have : IsScalarTower (WittVector p (PreTilt R p)) (BDeRhamPlus R p) (BDeRham R p) :=
    IsScalarTower.of_algebraMap_eq BDeRham.algebraMap_ainf_apply
  have eq : q = IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _
      (isUnit_mu_deRham hker) :=
    IsLocalization.ringHom_ext (Submonoid.powers (mu p ε))
      (hq.trans (IsLocalization.Away.lift_comp _ _).symm)
  rw [eq]
  exact etaleComparisonLattice_eq_span_range f (IsFractionRing.injective _ _)
    (ValuationRing.valuation (PreTilt R p) k)
    (fun x ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k x).symm) hε M
    (BDeRhamPlus R p) (BDeRham R p) (isUnit_mu_deRham hker) deRham_comp_constants m hm z t ht

/-- For a cyclic BKF module, the de Rham lattice is spanned by the image
of the period of a generator in the μ-inverted comparison. -/
theorem bDeRhamEtaleLattice_eq_span (m : M.carrier)
    (hm : Submodule.span (WittVector p (PreTilt R p)) {m} = ⊤)
    (z : Localization.Away (mu p ε))
    (q : Localization.Away (mu p ε) →+* BDeRham R p)
    (hq : q.comp (algebraMap _ (Localization.Away (mu p ε))) =
      algebraMap (WittVector p (PreTilt R p)) (BDeRham R p)) :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p (PreTilt R p)) (Localization.Away (mu p ε))
    ∀ t : (etaleRealization j hj).obj M,
      muEtaleEquiv f (IsFractionRing.injective _ _) (ValuationRing.valuation (PreTilt R p) k)
        (fun x ↦ (ValuationRing.mem_integer_iff (PreTilt R p) k x).symm) hε M
        (ModuleCat.ExtendScalars.oneTmul a M.carrier m) =
        z • ModuleCat.ExtendScalars.oneTmul (a.comp (padicConstants p (PreTilt R p)))
          ((etaleRealization j hj).obj M) t →
      bDeRhamEtaleLattice hε hker M = Submodule.span (BDeRhamPlus R p) {q z ⊗ₜ[ℤ_[p]] t} := by
  intro f j hj a t ht
  simpa only [Set.range_const] using bDeRhamEtaleLattice_eq_span_range hε hker M
    (fun _ : Unit ↦ m) (by simpa only [Set.range_const] using hm)
    (fun _ ↦ z) q hq (fun _ ↦ t) (fun _ ↦ ht)

end TauCeti.Perfectoid
