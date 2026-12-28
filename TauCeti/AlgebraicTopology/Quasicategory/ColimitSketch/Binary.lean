/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi

/-!
# Products of two sketches

We compare the product `X 0 ⊗ X 1` of two sketches with the product of the family `X`.

## Main results

* `SSet.ColimitSketch.isLocalEquivalence_finTwo`: the isomorphism `X 0 ⊗ X 1 ≅ ∏ X j` is a local
  equivalence.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- A product of two simplicial sets as a product of a family. -/
@[expose]
def piObj.finTwoIso (A : Fin 2 → SSet.{u}) : A 0 ⊗ A 1 ≅ piObj A where
  hom := piObj.lift (Fin.cases (fst _ _) (Fin.cases (snd _ _) nofun))
  inv := CartesianMonoidalCategory.lift (piObj.proj A 0) (piObj.proj A 1)
  hom_inv_id := by ext n x <;> rfl
  inv_hom_id := piObj.hom_ext fun j ↦ by fin_cases j <;> rfl

namespace ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- The product of two sketches is the product of the family. -/
theorem isLocalEquivalence_finTwo (X : Fin 2 → ColimitSketch K) :
    IsLocalEquivalence (X := (X 0).prod (X 1)) (Y := .pi X)
      (piObj.finTwoIso fun j ↦ (X j).carrier).hom := by
  refine .of_iso (X := (X 0).prod (X 1)) (Y := .pi X) (piObj.finTwoIso fun j ↦ (X j).carrier)
    (fun i φ hφ ↦ ?_) fun i φ hφ ↦ ?_
  · obtain ⟨h, h'⟩ | ⟨h', h⟩ := hφ
    · refine ⟨0, h, fun j hj ↦ ?_⟩
      obtain rfl : j = 1 := by omega
      exact h'
    · refine ⟨1, h, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      exact h'
  · obtain ⟨j, h, h'⟩ := hφ
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact .inl ⟨h, h' 1 (by decide)⟩
    · exact .inr ⟨h' 0 (by decide), h⟩

end SSet.ColimitSketch

end
