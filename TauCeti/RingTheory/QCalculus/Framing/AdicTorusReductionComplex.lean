/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusReduction
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusCoefficients

/-!
# Laurent logarithmic complexes at finite adic levels

The signed logarithmic q-derivatives act diagonally on Laurent polynomials.
Reduction of a completed form commutes with these operators, giving a
semilinear cochain map for every finite precision and every integer degree.
-/

public noncomputable section

open AddMonoidAlgebra CategoryTheory

namespace TauCeti.QTorus

open QCrys TauCeti.ExteriorAlgebra

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*}

local notation "Λ" => AddMonoidAlgebra R (ι → ℤ)

/-- The logarithmic q-derivative on the ordinary Laurent algebra. -/
def laurentLogDerivative (i : ι) : Module.End R Λ where
  toFun a := ofCoeff (Finsupp.ofSupportFinite (fun m ↦ laurentQInteger q (m i) * a.coeff m)
    (a.coeff.support.finite_toSet.subset fun m h ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro hm
      apply h
      simp [hm]))
  map_add' a b := by
    ext m
    change laurentQInteger q (m i) * (a.coeff m + b.coeff m) =
      laurentQInteger q (m i) * a.coeff m + laurentQInteger q (m i) * b.coeff m
    rw [mul_add]
  map_smul' r a := by
    ext m
    change laurentQInteger q (m i) * (r * a.coeff m) = r * (laurentQInteger q (m i) * a.coeff m)
    rw [mul_left_comm]

theorem coeff_laurentLogDerivative (i : ι) (a : Λ) (m : ι → ℤ) :
    (laurentLogDerivative q i a).coeff m = laurentQInteger q (m i) * a.coeff m := (rfl)

theorem laurentLogDerivative_commute (i j : ι) :
    Commute (laurentLogDerivative q i) (laurentLogDerivative q j) := by
  apply LinearMap.ext
  intro a
  ext m
  simp only [mul_apply_eq_comp, coeff_laurentLogDerivative, mul_left_comm]

theorem coeff_laurentLogDerivative_one (i : ι) (a : Λ) (m : ι → ℤ) :
    (laurentLogDerivative (1 : Rˣ) i a).coeff m = (m i : R) * a.coeff m := by
  rw [coeff_laurentLogDerivative, laurentQInteger_one_left]

variable (ι : Type*) [LinearOrder ι]

/-- The signed q-logarithmic complex of the Laurent polynomial algebra. -/
abbrev laurentLogComplex :=
  koszulCochainComplex (laurentLogDerivative q (ι := ι))
    (fun i j _ ↦ laurentLogDerivative_commute q i j)

theorem laurentLogComplex_d_coeff (k : ℤ) (x : (laurentLogComplex q ι).X k)
    (J : Finset ι) (m : ι → ℤ) :
    (((laurentLogComplex q ι).d k (k + 1) x).val J).coeff m =
      ∑ i ∈ J, basisEraseSign i J •
        (laurentQInteger q (m i) * (x.val (J.erase i)).coeff m) := by
  let f : AddMonoidAlgebra R (ι → ℤ) →ₗ[R] R :=
    { toFun := fun a ↦ a.coeff m
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change f _ = _
  erw [koszulCochainComplex_d_apply _ _ rfl, koszulCochainDifferential_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul_unit]
  rfl

variable (I : Ideal R) [IsAdicComplete I R] (n : ℕ)

local notation "σ" => Ideal.Quotient.mk (I ^ n)

variable (t : (R ⧸ I ^ n)ˣ) (h : Ideal.Quotient.mk (I ^ n) (q : R) = (t : R ⧸ I ^ n))

omit [LinearOrder ι] in
include h in
theorem laurentLogDerivative_reduction (i : ι)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))) :
    laurentLogDerivative t i (completedReduction I n x) =
      completedReduction I n (adicLogDerivative I q i x) := by
  ext m
  rw [coeff_laurentLogDerivative, coeff_completedReduction, coeff_completedReduction,
    completedCoeff_adicLogDerivative, map_mul, map_laurentQInteger (σ) q t h]

/-- Cochain-level reduction to Laurent polynomials modulo a power of the ideal. -/
def completedLogReduction : completedLogComplex I q ι ⟶
    ((ModuleCat.restrictScalars (σ)).mapHomologicalComplex _).obj (laurentLogComplex t ι) :=
  koszulSemilinearMap (fun i j _ ↦ adicLogDerivative_commute I q i j)
    (fun i j _ ↦ laurentLogDerivative_commute t i j) (completedReduction I n)
    (laurentLogDerivative_reduction q ι I n t h)

theorem completedLogReduction_coeff (k : ℤ) (x : (completedLogComplex I q ι).X k)
    (J : Finset ι) (m : ι → ℤ) :
    (Subtype.val (show (laurentLogComplex t ι).X k from
      ((completedLogReduction q ι I n t h).f k).hom x) J).coeff m =
      (σ) (completedCoeff I m (x.val J)) := by
  unfold completedLogReduction
  erw [koszulSemilinearMap_f_apply_val]
  exact coeff_completedReduction I n _ _

end TauCeti.QTorus
