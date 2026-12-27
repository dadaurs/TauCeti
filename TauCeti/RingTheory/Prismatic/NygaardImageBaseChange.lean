/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGrBaseChange
public import TauCeti.RingTheory.Prismatic.NygaardGrMapComparison

/-!
# The divided Frobenius image after flat base change

The image on the new algebra is generated additively by the old image
multiplied by Frobenius of the new scalars, reduced modulo the new ideal.
This is a Frobenius-twisted span. Using ordinary multiplication by
arbitrary scalars in the reduction would generally be incorrect.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  {φ : A →+* A} {ψ : B →+* B} (h : IsFrobeniusPushout φ ψ)

local notation "ι" => algebraMap A B

/-- The graded tensor equivalence with a specified target ideal. -/
def grBaseChangeOfEq {I : Ideal A} {J : Ideal B} (hJ : I.map ι = J) (n : ℕ) :
    B ⊗[A] gr φ I n ≃ₗ[B] gr ψ J n := by
  subst J
  exact grBaseChange h I n

theorem grBaseChangeOfEq_tmul {I : Ideal A} {J : Ideal B} (hJ : I.map ι = J) (n : ℕ)
    (b : B) (x : gr φ I n) :
    grBaseChangeOfEq h hJ n (b ⊗ₜ[A] x) = b • grMap h.commutes hJ.le n x := by
  subst J
  exact grBaseChange_tmul h I n b x

variable {d : A} {e : B} (hd : IsRegular d) (he : IsRegular e)
  (hJ : (span {d}).map (algebraMap A B) = span {e})

local notation "ρ" => Ideal.quotientMap (span {(e : B)}) ι
  (map_le_iff_le_comap.mp (le_of_eq hJ))
local notation "π" => Ideal.Quotient.mk (span {(e : B)})

variable (heq : algebraMap A B d = e)

include heq

/-- Divided Frobenius on pure tensors, with compatible generators. -/
theorem grDividedFrobenius_grBaseChangeOfEq (n : ℕ) (b : B) (x : gr φ (span {d}) n) :
    grDividedFrobenius ψ he n (grBaseChangeOfEq h hJ n (b ⊗ₜ[A] x)) =
      π (ψ b) * ρ (grDividedFrobenius φ hd n x) := by
  rw [grBaseChangeOfEq_tmul, map_smulₛₗ,
    grDividedFrobenius_grMap h.commutes hJ.le hd he (heq.trans (one_mul e).symm),
    map_one, one_pow, one_mul]
  rfl

include h in
/-- The entire image after flat base change. -/
theorem range_grDividedFrobenius_eq_closure (n : ℕ) :
    (grDividedFrobenius ψ he n).toAddMonoidHom.range =
      AddSubgroup.closure {z | ∃ (b : B) (y : A ⧸ span {d}),
        y ∈ Set.range (grDividedFrobenius φ hd n) ∧ π (ψ b) * ρ y = z} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := (grBaseChangeOfEq h hJ n).surjective x
    change grDividedFrobenius ψ he n (grBaseChangeOfEq h hJ n t) ∈ _
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
    | tmul b y =>
      rw [grDividedFrobenius_grBaseChangeOfEq h hd he hJ heq]
      exact AddSubgroup.subset_closure ⟨b, _, ⟨y, rfl⟩, rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨b, _, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, grDividedFrobenius_grBaseChangeOfEq h hd he hJ heq n b x⟩

end TauCeti.Prismatic.Nygaard
