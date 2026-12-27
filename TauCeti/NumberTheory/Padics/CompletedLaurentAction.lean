/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LaurentAction
public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra

/-!
# The lattice action on the completed Laurent tower

The lattice acts by algebra endomorphisms on the completed ring. When the
coefficients form a complete domain its invariants are precisely those
expansions supported on the integral lattice.
-/

public noncomputable section

namespace PadicInt

open Multiplicative AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  {R : Type*} [CommRing R] [TopologicalSpace R] {ζ : ℕ → R}
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  (I : Ideal R)

local notation "L[" m "]" => Localization.Away (m : ℤ)
local notation "A[" R "," p "," ι "]" => AddMonoidAlgebra R (ι → L[p])
local notation "B[" I "]" => Ideal.extendedIdealCompletion I (A[R,p,ι])

/-- Complete the Laurent tower action along the extended coefficient ideal. -/
def completedLaurentAction (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hc : ∀ n, ζ (n + 1) ^ p = ζ n) (I : Ideal R) :
    Multiplicative (ι → ℤ_[p]) →* (B[I] →ₐ[R] B[I]) where
  toFun g := I.extendedIdealCompletionMap (A := A[R,p,ι]) (B := A[R,p,ι])
    (laurentAction hζ hc g)
  map_one' := by
    rw [map_one]
    exact I.extendedIdealCompletionMap_id (A := A[R,p,ι])
  map_mul' g h := by
    rw [map_mul]
    exact I.extendedIdealCompletionMap_comp (laurentAction hζ hc g) (laurentAction hζ hc h)

theorem completedLaurentAction_apply (g : Multiplicative (ι → ℤ_[p])) :
    completedLaurentAction hζ hc I g =
      I.extendedIdealCompletionMap (laurentAction hζ hc g) := (rfl)

/-- The map into the completed algebra is equivariant. -/
theorem completedLaurentAction_of (g : Multiplicative (ι → ℤ_[p])) (a : A[R,p,ι]) :
    completedLaurentAction hζ hc I g (I.extendedIdealToCompletionₐ (A[R,p,ι]) a) =
      I.extendedIdealToCompletionₐ (A[R,p,ι]) (laurentAction hζ hc g a) := by
  rw [completedLaurentAction_apply, Ideal.extendedIdealToCompletionₐ,
    TauCeti.AlgFiltration.toCompletionₐ_apply, TauCeti.AlgFiltration.toCompletionₐ_apply,
    Ideal.extendedIdealCompletionMap_toCompletion]

variable [IsAdicComplete I R]

/-- Diagonal formula for a completed Laurent expansion. -/
theorem completedCoeff_laurentAction (g : Multiplicative (ι → ℤ_[p])) (a : B[I]) (x : ι → L[p]) :
    completedCoeff I x (completedLaurentAction hζ hc I g a) =
      laurentWeightCharacter hζ x g * completedCoeff I x a := by
  rw [completedLaurentAction_apply, laurentAction_apply, completedCoeff_twist,
    laurentEvaluation_apply]

/-- The fixed ring consists exactly of expansions with integral exponents. -/
theorem completedLaurentAction_fixed_iff [IsDomain R] (a : B[I]) :
    (∀ g, completedLaurentAction hζ hc I g a = a) ↔
      ∀ x, completedCoeff I x a ≠ 0 → ∃ z : ι → ℤ, ∀ i, algebraMap ℤ L[p] (z i) = x i := by
  constructor
  · intro ha x hx
    apply (laurentWeightCharacter_trivial_iff hζ x).mp
    intro g
    apply mul_right_cancel₀ hx
    rw [← completedCoeff_laurentAction hζ hc, ha, one_mul]
  · intro ha g
    apply completedCoeff_ext
    intro x
    rw [completedCoeff_laurentAction]
    by_cases hx : completedCoeff I x a = 0
    · rw [hx, mul_zero]
    rw [(laurentWeightCharacter_trivial_iff hζ x).mpr (ha x hx) g, one_mul]

end PadicInt
