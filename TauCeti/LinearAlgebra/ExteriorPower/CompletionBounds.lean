/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Extremal degrees of completed exterior powers

The completed zeroth exterior power is the completed scalar ring. Above
the number of module generators all completed powers vanish. This applies
to the completed positive differential forms of a formally unramified algebra.
-/

public noncomputable section

namespace exteriorPower

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The zeroth exterior power after completion. -/
@[expose] def completedZeroEquiv :
    AdicCompletion I (⋀[R]^0 M) ≃ₗ[AdicCompletion I R] AdicCompletion I R :=
  AdicCompletion.congr I (zeroEquiv R M)

theorem completedZeroEquiv_of (x : ⋀[R]^0 M) :
    completedZeroEquiv I M (AdicCompletion.of I _ x) =
      AdicCompletion.of I R (zeroEquiv R M x) := by
  exact AdicCompletion.map_of I (zeroEquiv R M).toLinearMap x

theorem completedZeroEquiv_of_ιMulti (f : Fin 0 → M) :
    completedZeroEquiv I M (AdicCompletion.of I _ (ιMulti R 0 f)) = 1 := by
  rw [completedZeroEquiv_of, zeroEquiv_ιMulti]
  rfl

/-- Completion of the zeroth exterior power is trivial over a complete base. -/
theorem bijective_of_zero [IsAdicComplete I R] :
    Function.Bijective (AdicCompletion.of I (⋀[R]^0 M)) := by
  have he : completedZeroEquiv I M ∘ AdicCompletion.of I (⋀[R]^0 M) =
      AdicCompletion.of I R ∘ zeroEquiv R M := funext (completedZeroEquiv_of I M)
  rw [← Function.Bijective.of_comp_iff' (completedZeroEquiv I M).bijective, he]
  exact (AdicCompletion.of_bijective I R).comp (zeroEquiv R M).bijective

variable {M}

/-- No new degrees above the number of generators arise from completion. -/
theorem subsingleton_completion_of_span {ι : Type*} [Finite ι] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) (i : ℕ) (hi : Nat.card ι < i) :
    Subsingleton (AdicCompletion I (⋀[R]^i M)) := by
  let := subsingleton_of_span_eq_top_of_card_lt (R := R) g hg i hi
  exact (AdicCompletion.of_bijective I (⋀[R]^i M)).2.subsingleton

/-- Every positive exterior power of the zero module is zero. -/
theorem subsingleton_succ (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] (n : ℕ) :
    Subsingleton (⋀[R]^(n + 1) M) :=
  subsingleton_of_span_eq_top_of_card_lt (R := R) (fun _ : Empty ↦ (0 : M))
    (Subsingleton.elim _ _) (n + 1) (by simp)

end exteriorPower

open scoped KaehlerDifferential

/-- The completed positive forms vanish for formally unramified algebras. -/
theorem Algebra.FormallyUnramified.subsingleton_completedForms
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyUnramified R S]
    (I : Ideal S) (n : ℕ) : Subsingleton (AdicCompletion I (⋀[S]^(n + 1) Ω[S⁄R])) :=
  exteriorPower.subsingleton_completion_of_span I (fun _ : Empty ↦ (0 : Ω[S⁄R]))
    (Subsingleton.elim _ _) (n + 1) (by simp)
