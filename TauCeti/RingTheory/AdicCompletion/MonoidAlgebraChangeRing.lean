/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebraCoefficients
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusReductionRing

/-!
# Change of rings on completed monoid algebras

At each target precision, continuity gives a finite source precision
from which we may compute the map by ordinary coefficient substitution.
In particular this substitution preserves convolution on completions.
-/

public noncomputable section

namespace AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {M : Type*} [AddMonoid M]
  (I : Ideal R) (J : Ideal S) [IsAdicComplete I R] [IsAdicComplete J S]
  (σ : R →+* S) (hI : I.FG) (hσ : I ≤ J.radical.comap σ)

local notation "A" => I.extendedIdealCompletion (AddMonoidAlgebra R M)
local notation "B" => J.extendedIdealCompletion (AddMonoidAlgebra S M)
local notation "F" => completedMapCoefficients (M := M) I J σ hI hσ

theorem completedReduction_ext {x y : B}
    (h : ∀ n, completedReduction J n x = completedReduction J n y) : x = y := by
  apply completedCoeff_ext J
  intro m
  refine (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  have he := congrArg (fun z : AddMonoidAlgebra (S ⧸ J ^ n) M ↦ z.coeff m) (h n)
  rw [coeff_completedReduction, coeff_completedReduction] at he
  exact Ideal.Quotient.eq.mp he

theorem completedReduction_mapCoefficients (n k : ℕ) (hk : I ^ k ≤ J.comap σ) (x : A) :
    completedReduction J n ((F) x) = mapRingHom M
      (Ideal.quotientMap (J ^ n) σ (show I ^ (k * n) ≤ (J ^ n).comap σ by
        rw [pow_mul, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hk) n))
      (completedReduction I (k * n) x) := by
  ext m
  rw [coeff_completedReduction, completedCoeff_mapCoefficients, coeff_mapRingHom,
    coeff_completedReduction]
  rfl

theorem completedMapCoefficients_one : (F) 1 = 1 := by
  have h := hσ
  rw [Ideal.comap_radical] at h
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h hI
  refine completedReduction_ext J fun n ↦ ?_
  rw [completedReduction_mapCoefficients I J σ hI hσ n k hk, completedReduction_one,
    completedReduction_one, map_one]

theorem completedMapCoefficients_mul (hJ : J.FG) (x y : A) :
    (F) (x * y) = (F) x * (F) y := by
  have h := hσ
  rw [Ideal.comap_radical] at h
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h hI
  refine completedReduction_ext J fun n ↦ ?_
  simp only [completedReduction_mul J n hJ, completedReduction_mapCoefficients I J σ hI hσ n k hk,
    completedReduction_mul I _ hI, map_mul]

/-- Continuous coefficient substitution as a ring homomorphism. -/
def completedChangeRing (hJ : J.FG) : A →+* B where
  toFun := (F)
  map_one' := completedMapCoefficients_one I J σ hI hσ
  map_mul' := completedMapCoefficients_mul I J σ hI hσ hJ
  map_zero' := map_zero (F)
  map_add' := map_add (F)

theorem completedChangeRing_apply (hJ : J.FG) (x : A) :
    completedChangeRing I J σ hI hσ hJ x = (F) x := (rfl)

end AddMonoidAlgebra
