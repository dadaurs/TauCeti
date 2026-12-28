/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicTorus
public import TauCeti.RingTheory.QCalculus.Framing.AdicTorusComplex

/-!
# Multiplication of integral logarithmic forms

Each direction on the left twists the coefficient on the right. The
shuffle signs come from the ordered indices of logarithmic differentials.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open PadicInt QTorus TauCeti.ExteriorAlgebra

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I)

local notation "Ω" => I.extendedIdealCompletion (AddMonoidAlgebra R (Fin d → ℤ))
local notation "L" => completedLogComplex I q (Fin d)
local notation "γ" => completedAdicTorusAction (ι := Fin d) ht hp hq

/-- The twist of a coefficient by a set of logarithmic differentials. -/
def torusTwist (J : Finset (Fin d)) : Ω →ₐ[R] Ω :=
  (γ) (∏ j ∈ J, Multiplicative.ofAdd (Pi.single j 1))

/-- Signed shuffle with the twisted right action on the completed torus. -/
def torusShuffle (x y : Finset (Fin d) → Ω) (J : Finset (Fin d)) : Ω :=
  ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
    (x (J \ T) * torusTwist d ht hp hq (J \ T) (y T))

theorem torusShuffle_mem (m n : ℕ) (x : (L).X (m : ℤ)) (y : (L).X (n : ℤ)) :
    torusShuffle d ht hp hq x.val y.val ∈ koszulCochainsInt R (Fin d) Ω ↑(m + n) := by
  apply mem_koszulCochainsInt.mpr
  intro J hJ
  apply Finset.sum_eq_zero
  intro T hT
  have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT)
  by_cases hx : ((J \ T).card : ℤ) = m
  · have hy : (T.card : ℤ) ≠ n := by omega
    rw [mem_koszulCochainsInt.mp y.property T hy, map_zero, mul_zero, smul_zero]
  · rw [mem_koszulCochainsInt.mp x.property _ hx, zero_mul, smul_zero]

/-- Multiplication of homogeneous integral logarithmic forms. -/
def torusFormProduct (m n : ℕ) :
    (L).X (m : ℤ) →ₗ[R] (L).X (n : ℤ) →ₗ[R] (L).X (↑(m + n) : ℤ) := by
  change koszulCochainsInt R (Fin d) Ω (m : ℤ) →ₗ[R]
    koszulCochainsInt R (Fin d) Ω (n : ℤ) →ₗ[R] koszulCochainsInt R (Fin d) Ω ↑(m + n)
  refine LinearMap.mk₂ R (fun x y ↦ ⟨_, torusShuffle_mem d ht hp hq m n x y⟩)
    ?_ ?_ ?_ ?_ <;> intros <;> apply Subtype.ext <;> funext J <;>
    simp only [torusShuffle, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
      map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum] <;>
    apply Finset.sum_congr rfl <;> intros <;> exact smul_comm _ _ _

theorem torusTwist_eq (J : Finset (Fin d)) :
    torusTwist d ht hp hq J =
      (γ) (∏ j ∈ J, Multiplicative.ofAdd (Pi.single j 1)) := (rfl)

theorem torusFormProduct_apply (m n : ℕ) (x : (L).X (m : ℤ)) (y : (L).X (n : ℤ))
    (J : Finset (Fin d)) :
    (torusFormProduct d ht hp hq m n x y).val J =
      ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
        (x.val (J \ T) * torusTwist d ht hp hq (J \ T) (y.val T)) := (rfl)

end TauCeti.IntegerLattice
