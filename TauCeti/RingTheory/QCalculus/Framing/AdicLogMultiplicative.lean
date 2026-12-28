/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogProduct
public import TauCeti.RingTheory.QCalculus.Framing.AdicLogFrobenius

/-!
# The logarithmic power map preserves the twisted product

Dilation intertwines the twist at q^a with the twist at q. On products
of homogeneous forms the two degree factors multiply to the degree
factor of the product. This holds before passing to cohomology.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open PadicInt QTorus QCrys AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I)

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R (Fin d → ℤ))

theorem completedCoeff_torusTwist (J : Finset (Fin d)) (x : Ω) (m : Fin d → ℤ) :
    completedCoeff I m (torusTwist d ht hp hq J x) =
      (∏ j ∈ J, (↑(q ^ m j) : R)) * completedCoeff I m x := by
  rw [torusTwist_eq, completedCoeff_adicTorusAction, map_prod]
  simp only [adicWeight_single]

variable (a : ℕ) (ha : a ≠ 0) {q' : Rˣ} (hq' : (q' : R) - 1 ∈ I) (e : q' = q ^ a)

local notation "D" => adicDilation I a (Fin d)
local notation "E" => scaleExponent a (Fin d)

include ha e in
theorem torusTwist_dilation (J : Finset (Fin d)) (x : Ω) :
    torusTwist d ht hp hq J ((D) x) = (D) (torusTwist d ht hp hq' J x) := by
  apply completedCoeff_ext I
  intro m
  rw [completedCoeff_torusTwist, adicDilation_apply, adicDilation_apply]
  by_cases h : m ∈ Set.range E
  · obtain ⟨z, rfl⟩ := h
    rw [completedCoeff_mapDomain I E (scaleExponent_injective _ _ ha),
      completedCoeff_mapDomain I E (scaleExponent_injective _ _ ha), completedCoeff_torusTwist]
    simp only [scaleExponent_apply, zpow_mul, zpow_natCast, e]
  · rw [completedCoeff_mapDomain_of_notMem I E h, completedCoeff_mapDomain_of_notMem I E h,
      mul_zero]

variable (hr : IsSMulRegular R (laurentQInteger q a))

local notation "F" => adicLogFrobenius I (Fin d) q a ha hr e
local notation "L" => completedLogComplex I q' (Fin d)

theorem adicLogFrobenius_product (m n : ℕ) (x : (L).X (m : ℤ)) (y : (L).X (n : ℤ)) :
    (F).f ↑(m + n) (torusFormProduct d ht hp hq' m n x y) =
      torusFormProduct d ht hp hq m n ((F).f m x) ((F).f n y) := by
  apply Subtype.ext
  funext J
  rw [adicLogFrobenius_apply, torusFormProduct_apply, torusFormProduct_apply,
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [adicLogFrobenius_apply, adicLogFrobenius_apply, map_zsmul_unit, map_smul,
    torusTwist_dilation d ht hp hq a ha hq' e, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, map_mul, smul_comm]
  simp only [Int.toNat_natCast, pow_add]

end TauCeti.IntegerLattice
