/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedMultinerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Family
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Cartesian multinerve diagrams with reversed auxiliary directions

We label the distinguished directions by `none` and `some none`, leaving
`some (some i)` for each auxiliary direction. A multisimplex is a diagram in
a simplicial set with all coordinate rectangles pullbacks in the sense of
limit cones. Restricting the first two directions to the compactification
bisimplex induces an equivalence of diagram homotopy categories for any
choice of reversed auxiliary directions.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 3.16, Theorems 4.27 and 5.4.
-/

open CategoryTheory Simplicial CategoryTheory.Prod

universe u

namespace TauCeti

variable {I : Type} {C : SSet.{u}}

/-- The cartesian multisimplicial nerve with edge conditions `E`. -/
@[expose]
public noncomputable def cartesianMultinerve (E : I → Set (C _⦋1⦌)) :
    (I → SimplexCategoryᵒᵖ) ⥤ Type u :=
  restrictedMultinerve E (fun _ _ => { r | SSet.IsPullbackSquare r })

namespace restrictedMultinerve

/-- Insert two degrees before the auxiliary directions. -/
@[expose]
public def prependPair :
    (I → SimplexCategoryᵒᵖ) × (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⥤
      (Option (Option I) → SimplexCategoryᵒᵖ) where
  obj n
    | none => n.2.1
    | some none => n.2.2
    | some (some i) => n.1 i
  map f
    | none => f.2.1
    | some none => f.2.2
    | some (some i) => f.1 i
  map_id _ := by
    apply Pi.ext
    rintro (_ | _ | i) <;> rfl
  map_comp _ _ := by
    apply Pi.ext
    rintro (_ | _ | i) <;> rfl

end restrictedMultinerve

namespace cartesianMultinerve

variable (E : Option (Option I) → Set (C _⦋1⦌)) (L : Set I) [DecidablePred (· ∈ L)]

/-- Treat a cartesian grid as a bisimplex parametrized by the remaining coordinates. -/
@[expose]
public noncomputable def family :
    (I → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  Functor.curry.obj (restrictedMultinerve.prependPair ⋙ cartesianMultinerve E)

/-- The cartesian multinerve diagonal with the auxiliary directions in `L` reversed. -/
@[expose]
public noncomputable def diagonal : SSet.{u} :=
  familyDiagonal (signedParameter L ⋙ family E)

/-- Forget the part below the diagonal of the first two axes, retaining the
coherent pullback squares on the compactification bisimplex. -/
@[expose]
public noncomputable def restrict : diagonal E L ⟶
    compactificationBisimplex.op.prod' (signedParameter L ⋙ family E) ⋙ Functor.hom _ :=
  multiRestrictedDiagonalMap L (family E)

/-- An explicit formula for restriction of a cartesian grid. Auxiliary
coordinates are held fixed while the first two coordinates are restricted. -/
public lemma restrict_app_app_apply {n : SimplexCategoryᵒᵖ} (x : (diagonal E L).obj n)
    (pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
    (a : (compactificationBisimplex.{u}.obj n.unop).obj pq) :
    (((restrict E L).app n x).app pq a).val =
      restrictedMultinerve.operator (restrictedMultinerve.prependPair.map
        (𝟙 (fun _ : I => n) ×ₘ
          ((compactificationBisimplex.objEquiv a).val.1.op ×ₘ
            (compactificationBisimplex.objEquiv a).val.2.op))) ≫ x.val := by
  exact congrArg Subtype.val (multiRestrictedDiagonalMap_app_app_apply L (family E) x pq a)

/-- Triangular restriction of cartesian multisimplicial grids induces an
equivalence of homotopy categories of diagrams in any quasicategory. -/
public theorem restrict_isEquivalence_hoFunctor (Q : SSet.{u}) [Q.Quasicategory] :
    (SSet.hoFunctor.map
      ((MonoidalClosed.pre (restrict E L)).app Q)).toFunctor.IsEquivalence :=
  multiRestrictedDiagonalMap_isEquivalence_hoFunctor L (family E) Q

end cartesianMultinerve

end TauCeti
