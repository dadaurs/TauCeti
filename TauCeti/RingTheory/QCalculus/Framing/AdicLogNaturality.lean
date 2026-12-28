/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogFrobenius
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusCoefficients

/-!
# Naturality of logarithmic Frobenius under coefficient changes

A continuous homomorphism carrying q to t commutes with exponent dilation
on the completed Laurent algebra. The logarithmic Frobenius square then
commutes in every degree, including the powers of the q-integer weights.
-/

public noncomputable section

namespace TauCeti.QTorus

open CategoryTheory AddMonoidAlgebra QCrys

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  (I : Ideal R) (J : Ideal S) [IsAdicComplete I R] [IsAdicComplete J S]
  (hI : I.FG) (hσ : I ≤ J.radical.comap σ) (ι : Type*) (m : ℕ) (hm : m ≠ 0)

local notation "F" => completedMapCoefficients I J σ hI hσ
local notation "E" => scaleExponent m ι

include hm in
theorem adicDilation_changeCoefficients
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))) :
    (F) (adicDilation I m ι x) = adicDilation J m ι ((F) x) := by
  apply completedCoeff_ext J
  intro k
  rw [completedCoeff_mapCoefficients, adicDilation_apply, adicDilation_apply]
  by_cases hk : k ∈ Set.range E
  · obtain ⟨z, rfl⟩ := hk
    rw [completedCoeff_mapDomain I E (scaleExponent_injective m ι hm),
      completedCoeff_mapDomain J E (scaleExponent_injective m ι hm),
      completedCoeff_mapCoefficients]
  · rw [completedCoeff_mapDomain_of_notMem I E hk, completedCoeff_mapDomain_of_notMem J E hk,
      map_zero]

theorem completedRestriction_changeCoefficients
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))) :
    (F) (completedRestriction I E (scaleExponent_injective m ι hm) x) =
      completedRestriction J E (scaleExponent_injective m ι hm) ((F) x) := by
  apply completedCoeff_ext J
  intro k
  rw [completedCoeff_mapCoefficients, completedCoeff_restriction, completedCoeff_restriction,
    completedCoeff_mapCoefficients]

variable [LinearOrder ι] {q : Rˣ} {t : Sˣ} (hq : σ q = t)
  (ha : IsSMulRegular R (laurentQInteger q m)) (hb : IsSMulRegular S (laurentQInteger t m))

local notation "res" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)

@[reassoc]
theorem adicLogFrobenius_changeCoefficients {q' : Rˣ} {t' : Sˣ}
    (e : q' = q ^ m) (e' : t' = t ^ m) (hq' : σ q' = t') :
    adicLogFrobenius I ι q m hm ha e ≫ completedLogChange σ q t I J hI hσ hq ι =
      completedLogChange σ q' t' I J hI hσ hq' ι ≫
        (res).map (adicLogFrobenius J ι t m hm hb e') := by
  apply HomologicalComplex.hom_ext
  intro i
  refine ConcreteCategory.ext_apply fun x ↦ ?_
  change (show (completedLogComplex J t ι).X i from
    ((completedLogChange σ q t I J hI hσ hq ι).f i).hom
      ((adicLogFrobenius I ι q m hm ha e).f i x)) =
    (adicLogFrobenius J ι t m hm hb e').f i
      (show (completedLogComplex J t' ι).X i from
        ((completedLogChange σ q' t' I J hI hσ hq' ι).f i).hom x)
  apply Subtype.ext
  funext s
  rw [completedLogChange_apply, adicLogFrobenius_apply, adicLogFrobenius_apply,
    completedLogChange_apply, map_smulₛₗ, map_pow, map_laurentQInteger σ q t hq,
    adicDilation_changeCoefficients σ I J hI hσ ι m hm]

end TauCeti.QTorus
