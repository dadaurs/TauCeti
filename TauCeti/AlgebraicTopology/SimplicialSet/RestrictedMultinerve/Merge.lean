/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedMultinerve.Cartesian
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedMultinerve.DiagonalSquare

/-!
# Partial diagonals of cartesian multinerves

We construct the natural comparison of Liu–Zheng Theorem 5.4 before and after
taking the diagonal with reversed auxiliary directions. Merging the first two
directions requires only that a composite with first edge in the second marking
and last edge in the first marking belong to the merged marking. All coordinate
rectangles in the merged diagram are pullbacks by pasting.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 5.4.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite CategoryTheory.Prod

universe u

namespace TauCeti

namespace restrictedMultinerve

variable {I : Type}

/-- A simplicial operator in each factor commutes with duplicating a direction
when the same operator is used for both copies. -/
@[reassoc]
public lemma operator_duplicate {m n : Option I → SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    operator.{u} f ≫ duplicate (factors m) =
      duplicate (factors n) ≫ operator
        ((CategoryTheory.Pi.comap (fun _ => SimplexCategoryᵒᵖ)
          (Option.join : Option (Option I) → Option I)).map f) := by
  apply Pi.hom_ext
  intro j
  erw [Category.assoc, duplicate_π, Category.assoc]
  unfold operator
  erw [Limits.Pi.map_π, Limits.Pi.map_π, duplicate_π_assoc]
  rfl

end restrictedMultinerve

namespace cartesianMultinerve

open restrictedMultinerve

variable {I : Type} {C : SSet.{u}} [C.Quasicategory]
  {E : Option (Option I) → Set (C _⦋1⦌)} {E₀ : Set (C _⦋1⦌)}
  (h : ∀ t : C _⦋2⦌, C.δ 2 t ∈ E (some none) → C.δ 0 t ∈ E none → C.δ 1 t ∈ E₀)

/-- Merge the leading two directions before taking the diagonal. -/
@[expose]
public def merge :
    CategoryTheory.Pi.comap (fun _ => SimplexCategoryᵒᵖ)
      (Option.join : Option (Option I) → Option I) ⋙ cartesianMultinerve E ⟶
        cartesianMultinerve (mergeMarkings E E₀) where
  app n := TypeCat.ofHom fun F =>
    ⟨duplicate (factors n) ≫ F.val, F.property.duplicate_cartesian h⟩
  naturality m n f := by
    refine ConcreteCategory.hom_ext _ _ fun F => Subtype.ext ?_
    exact (operator_duplicate_assoc f F.val).symm

variable (L : Set I) [DecidablePred (· ∈ L)]

/-- The operator for the target diagonal, with its merged direction covariant. -/
@[expose]
public def mergedParameter : SimplexCategoryᵒᵖ ⥤ (Option I → SimplexCategoryᵒᵖ) where
  obj n _ := n
  map θ
    | none => θ
    | some i => (signedParameter L).map θ i
  map_id n := by
    apply Pi.ext
    rintro (_ | i)
    · rfl
    · exact congrFun ((signedParameter L).map_id n) i
  map_comp f g := by
    apply Pi.ext
    rintro (_ | i)
    · rfl
    · exact congrFun ((signedParameter L).map_comp f g) i

/-- Liu–Zheng's comparison on diagonals, with the directions in `L` reversed. -/
@[expose]
public def diagonalMerge :
    mergedParameter L ⋙ CategoryTheory.Pi.comap (fun _ => SimplexCategoryᵒᵖ)
      (Option.join : Option (Option I) → Option I) ⋙ cartesianMultinerve E ⟶
        mergedParameter L ⋙ cartesianMultinerve (mergeMarkings E E₀) :=
  Functor.whiskerLeft (mergedParameter L) (merge h)

/-- The comparison on simplices is restriction to the partial diagonal. -/
public lemma diagonalMerge_app_apply (n : SimplexCategoryᵒᵖ)
    (x : (cartesianMultinerve E).obj (fun _ => n)) :
    ((diagonalMerge h L).app n x).val =
      duplicate (factors (fun _ : Option I => n)) ≫ x.val :=
  (rfl)

end cartesianMultinerve

end TauCeti
