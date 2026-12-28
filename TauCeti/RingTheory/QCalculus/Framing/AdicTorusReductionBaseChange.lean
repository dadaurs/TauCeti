/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusReductionKoszul
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusReductionComplex

/-!
# Integral base change for the completed logarithmic q-de Rham complex

For finitely many Laurent coordinates and a finitely generated ideal of
definition, arbitrary finite adic reductions of the completed complex are
the ordinary Laurent polynomial complexes with the reduced parameter.
In particular, when the parameter specializes to one, the new differential
is the usual signed logarithmic derivative, also on negative exponents.

These are isomorphisms of complexes for ordinary extension of scalars.
-/

public noncomputable section

open AddMonoidAlgebra CategoryTheory TensorProduct

namespace TauCeti.QTorus

open QCrys TauCeti.ExteriorAlgebra

variable {R : Type*} [CommRing R] (q : Rˣ) (ι : Type*) [LinearOrder ι] [Finite ι]
  (I : Ideal R) [IsAdicComplete I R] (n : ℕ)
  (t : (R ⧸ I ^ n)ˣ) (h : Ideal.Quotient.mk (I ^ n) (q : R) = (t : R ⧸ I ^ n))
  (hI : I.FG)

local notation "σ" => Ideal.Quotient.mk (I ^ n)
local notation "K" => completedLogComplex I q ι
local notation "F" => Functor.mapHomologicalComplex (ModuleCat.extendScalars (σ))
  (ComplexShape.up ℤ)

/-- Reduce the completed q-logarithmic complex to the Laurent complex modulo a power. -/
def completedLogReductionIso : (F).obj (K) ≅ laurentLogComplex t ι :=
  let g := completedReduction (M := ι → ℤ) I n
  let hD := fun i j (_ : i ≠ j) ↦ adicLogDerivative_commute I q (ι := ι) i j
  let hE := fun i j (_ : i ≠ j) ↦ laurentLogDerivative_commute t (ι := ι) i j
  let hg := laurentLogDerivative_reduction q ι I n t h
  have := isIso_koszulReductionMap (I ^ n) g hD hE hg
    (surjective_completedReduction I n) (fun x ↦ (completedReduction_eq_zero_iff I n hI x).mp)
  asIso (koszulReductionMap (I ^ n) g hD hE hg)

theorem completedLogReductionIso_hom_coeff (k : ℤ) (x : (K).X k)
    (J : Finset ι) (m : ι → ℤ) :
    ((((completedLogReductionIso q ι I n t h hI).hom.f k)
        ((1 : R ⧸ I ^ n) ⊗ₜ[R] x)).val J).coeff m =
      (σ) (completedCoeff I m (x.val J)) := by
  unfold completedLogReductionIso
  erw [asIso_hom, koszulReductionMap_one_tmul]
  exact coeff_completedReduction I n _ _

theorem completedLogReductionIso_hom_adjoint :
    (((ModuleCat.extendRestrictScalarsAdj (σ)).mapHomologicalComplex _).homEquiv
      (K) (laurentLogComplex t ι)) (completedLogReductionIso q ι I n t h hI).hom =
      completedLogReduction q ι I n t h := by
  apply HomologicalComplex.Hom.ext
  funext k
  rw [Adjunction.mapHomologicalComplex_homEquiv_f]
  apply ConcreteCategory.hom_ext
  intro x
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  apply Subtype.ext
  funext J
  ext m
  exact (completedLogReductionIso_hom_coeff q ι I n t h hI k x J m).trans
    (completedLogReduction_coeff q ι I n t h k x J m).symm

/-- Specialization at a parameter congruent to one. -/
def completedLogReductionOneIso (hq : (q : R) - 1 ∈ I ^ n) :
    (F).obj (K) ≅ laurentLogComplex (1 : (R ⧸ I ^ n)ˣ) ι :=
  completedLogReductionIso q ι I n 1 (by
    change (σ) (q : R) = 1
    rw [← sub_eq_zero, ← map_one (σ), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hq) hI

omit [Finite ι] in
theorem laurentLogComplex_one_d_coeff (k : ℤ) (x : (laurentLogComplex (1 : Rˣ) ι).X k)
    (J : Finset ι) (m : ι → ℤ) :
    (((laurentLogComplex (1 : Rˣ) ι).d k (k + 1) x).val J).coeff m =
      ∑ i ∈ J, basisEraseSign i J •
        ((m i : R) * (x.val (J.erase i)).coeff m) := by
  simp only [laurentLogComplex_d_coeff, laurentQInteger_one_left]

end TauCeti.QTorus
