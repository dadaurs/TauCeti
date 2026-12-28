/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogNaturality
public import TauCeti.RingTheory.QCalculus.Framing.AdicLogNaturalitySemilinear
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Change of coefficients for divided logarithmic Frobenius

The coefficient-change square commutes with the divided substitution
itself. It suffices to compare the weighted maps because the target
comparison is a monomorphism on the logarithmic complex.
-/

public noncomputable section

namespace TauCeti.QTorus

open CategoryTheory AddMonoidAlgebra QCrys CochainComplex

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  (I : Ideal R) (J : Ideal S) [IsAdicComplete I R] [IsAdicComplete J S]
  (hI : I.FG) (hσ : I ≤ J.radical.comap σ) (ι : Type*) [LinearOrder ι]
  (m : ℕ) (hm : m ≠ 0) {q : Rˣ} {t : Sˣ} (hq : σ q = t)
  (ha : IsSMulRegular R (laurentQInteger q m)) (hb : IsSMulRegular S (laurentQInteger t m))

local notation "res" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "A" => isSMulRegular_koszulCochainComplex_X (adicLogDerivative I q (ι := ι))
  (fun i j _ ↦ adicLogDerivative_commute I q i j) (isSMulRegular_completed I ha)
local notation "B" => isSMulRegular_koszulCochainComplex_X (adicLogDerivative J t (ι := ι))
  (fun i j _ ↦ adicLogDerivative_commute J t i j) (isSMulRegular_completed J hb)

@[reassoc]
theorem adicDilationMap_changeCoefficients :
    adicDilationMap I q m ι ha hm ≫
        principalDecalageSemilinearMap σ (A) (B) (map_laurentQInteger σ q t hq m)
          (completedLogChange σ q t I J hI hσ hq ι) =
      completedLogChange σ (q ^ m) (t ^ m) I J hI hσ
        (by rw [Units.val_pow_eq_pow_val, map_pow, hq, Units.val_pow_eq_pow_val]) ι ≫
        (res).map (adicDilationMap J t m ι hb hm) := by
  rw [← cancel_mono ((res).map (principalDecalageComparison (B)
      (isZero_completedLogComplex_X J ι t))),
    Category.assoc, Category.assoc, ← Functor.map_comp,
    principalDecalageSemilinearMap_comparison σ _ (A) (B) _
      (isZero_completedLogComplex_X I ι q) (isZero_completedLogComplex_X J ι t),
    adicDilationMap_comparison_assoc I ι q m hm ha,
    adicDilationMap_comparison J ι t m hm hb]
  exact adicLogFrobenius_changeCoefficients σ I J hI hσ ι m hm hq ha hb rfl rfl _

end TauCeti.QTorus
