/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebraChangeRing
public import TauCeti.RingTheory.QCalculus.Framing.AdicLogMultiplicative
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusCoefficients

/-!
# Functoriality of the twisted product on logarithmic forms

A continuous change of coefficients carrying q to t respects every
coordinate twist. Hence it respects products, also after composition
with the weighted logarithmic Frobenius.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open QTorus AddMonoidAlgebra QCrys

variable {p : ℕ} [Fact p.Prime] (d : ℕ)
  {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
  {I : Ideal R} {J : Ideal S} [IsAdicComplete I R] [IsAdicComplete J S]
  [v : TopologicalSpace R] [w : TopologicalSpace S]
  (hv : v = I.adicTopology) (hw : w = J.adicTopology)
  (hp : (p : R) ∈ I) (hp' : (p : S) ∈ J)
  {q : Rˣ} {t : Sˣ} (hq : (q : R) - 1 ∈ I) (ht : (t : S) - 1 ∈ J)
  (hI : I.FG) (hJ : J.FG) (hσ : I ≤ J.radical.comap σ) (he : σ q = t)

local notation "F" => completedMapCoefficients I J σ hI hσ
local notation "X" => completedLogComplex I q (Fin d)
local notation "Y" => completedLogComplex J t (Fin d)
local notation "C" => completedLogChange σ q t I J hI hσ he (Fin d)

include he in
theorem torusTwist_changeCoefficients (T : Finset (Fin d))
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R (Fin d → ℤ))) :
    (F) (torusTwist d hv hp hq T x) = torusTwist d hw hp' ht T ((F) x) := by
  apply completedCoeff_ext J
  intro m
  rw [completedCoeff_mapCoefficients, completedCoeff_torusTwist,
    completedCoeff_torusTwist, completedCoeff_mapCoefficients, map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have h : Units.map σ.toMonoidHom q = t := Units.ext he
  exact congrArg Units.val ((map_zpow (Units.map σ.toMonoidHom) q (m j)).trans
    (congrArg (· ^ m j) h))

/-- The coefficient map viewed on the original underlying form modules. -/
def logChangeForm (i : ℤ) (x : (X).X i) : (Y).X i := ((C).f i).hom x

local notation "changeForm" => logChangeForm d σ hI hσ he

omit [TopologicalSpace R] [TopologicalSpace S] in
theorem logChangeForm_apply (i : ℤ) (x : (X).X i) (T : Finset (Fin d)) :
    (changeForm i x).val T = (F) (x.val T) :=
  completedLogChange_apply σ q t I J hI hσ he (Fin d) i x T

include hJ in
theorem completedLogChange_product (m n : ℕ) (x : (X).X (m : ℤ)) (y : (X).X (n : ℤ)) :
    changeForm ↑(m + n) (torusFormProduct d hv hp hq m n x y) =
      torusFormProduct d hw hp' ht m n (changeForm m x) (changeForm n y) := by
  apply Subtype.ext
  funext T
  rw [logChangeForm_apply, torusFormProduct_apply, torusFormProduct_apply, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [logChangeForm_apply, logChangeForm_apply, map_zsmul_unit,
    completedMapCoefficients_mul I J σ hI hσ hJ,
    torusTwist_changeCoefficients d σ hv hw hp hp' hq ht hI hσ he]

variable (a : ℕ) (ha : a ≠ 0) {t' : Sˣ} (ht' : (t' : S) - 1 ∈ J)
  (he' : σ q = t') (e : t' = t ^ a) (hr : IsSMulRegular S (laurentQInteger t a))

local notation "G" => logChangeForm d σ hI hσ he'
local notation "φ" => adicLogFrobenius J (Fin d) t a ha hr e

include hJ ht' in
theorem semilinearLogFrobenius_product (m n : ℕ) (x : (X).X (m : ℤ)) (y : (X).X (n : ℤ)) :
    (φ).f ↑(m + n) ((G) ↑(m + n) (torusFormProduct d hv hp hq m n x y)) =
      torusFormProduct d hw hp' ht m n ((φ).f m ((G) m x)) ((φ).f n ((G) n y)) := by
  rw [completedLogChange_product d σ hv hw hp hp' hq ht' hI hJ hσ he',
    adicLogFrobenius_product d hw hp' ht a ha ht' e hr]

end TauCeti.IntegerLattice
