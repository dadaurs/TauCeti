/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseTrivialFibration

/-!
# Fibrewise equivalences on total quasicategories

A functor of coCartesian fibrations over a quasicategory which is a categorical equivalence on every
fibre is a categorical equivalence of the total quasicategories, and it reflects coCartesian edges.

## Main results

* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.isCategoricalEquivalence`
* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.isCoCartesian_map_iff`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.1.5 and Corollary 2.4.4.4.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial

namespace SSet.CoCartesianFunctor

variable {V W S : SSet.{u}} [S.Quasicategory] {p : V ⟶ S} {p' : W ⟶ S} [CoCartesianFibration p]
  [CoCartesianFibration p'] {F : CoCartesianFunctor p p'}

/-- **A fibrewise equivalence is a categorical equivalence of the total quasicategories.** -/
theorem IsFiberwiseEquivalence.isCategoricalEquivalence (hF : F.IsFiberwiseEquivalence)
    [V.Quasicategory] [W.Quasicategory] :
    QCat.IsCategoricalEquivalence (X := ⟨V, inferInstance⟩) (Y := ⟨W, inferInstance⟩)
      (ObjectProperty.homMk F.hom) := by
  obtain ⟨P, r, u, c, hr, hu, hcr, hcu, -⟩ := F.exists_factorization hF
  have : InnerFibration r := (CategoricalFibration.of_rlp_monomorphisms hr).toInnerFibration
  have : P.Quasicategory := quasicategory_of_innerFibration r
  let A : QCat.{u} := ⟨V, inferInstance⟩
  let B : QCat.{u} := ⟨P, inferInstance⟩
  let D : QCat.{u} := ⟨W, inferInstance⟩
  let c' : A ⟶ B := ObjectProperty.homMk c
  let r' : B ⟶ A := ObjectProperty.homMk r
  let u' : B ⟶ D := ObjectProperty.homMk u
  have h₁ : c' ≫ r' = 𝟙 A := by ext1; exact hcr
  have h₂ : c' ≫ u' = ObjectProperty.homMk F.hom := by ext1; exact hcu
  have h₃ : QCat.IsCategoricalEquivalence c' :=
    .of_comp_right (g := r') (.of_rlp_monomorphisms hr) (h₁ ▸ .id A)
  exact h₂ ▸ h₃.comp (.of_rlp_monomorphisms hu)

/-- **Fibrewise equivalences reflect coCartesian edges.** -/
theorem IsFiberwiseEquivalence.isCoCartesian_map_iff (hF : F.IsFiberwiseEquivalence)
    {x y : V _⦋0⦌} (e : Edge x y) :
    (e.map F.hom).IsCoCartesian p' ↔ e.IsCoCartesian p := by
  refine ⟨fun he ↦ ?_, F.isCoCartesian_map e⟩
  obtain ⟨P, r, u, c, hr, hu, hcr, hcu, hur⟩ := F.exists_factorization hF
  have h₁ : ((e.map c).map u).IsCoCartesian p' :=
    he.of_edge_eq (congrArg (fun G ↦ G.app _ e.edge) hcu.symm)
  have h₂ : ((e.map c).map r).IsCoCartesian p := ((e.map c).isCoCartesian_comp_iff_of_rlp hr).1
    (hur ▸ ((e.map c).isCoCartesian_comp_iff_of_rlp hu).2 h₁)
  exact h₂.of_edge_eq (congrArg (fun G ↦ G.app _ e.edge) hcr)

end SSet.CoCartesianFunctor

end
