/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UnitCorrespondence
import TauCeti.AlgebraicTopology.Quasicategory.Classification.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SimplexCone
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic

/-!
# The functor to a quasicategory of pairs

Let `S` be a strict family of `κ`-presentable symmetric monoidal quasicategories over `K`, with
`κ`-compact points `x` and `y` of its members over the undercategory of a vertex `c`. If a left
fibration `r : Y ⟶ RexCardinal κ` classifies pairs of objects, then the pairs `(D^κ; x, y)` are the
values of a functor from the undercategory of `c` to `Y`. Its composite with `r` is the composite of
the classifying map of `S` with the functor to underlying quasicategories.

## Main results

* `SSet.PresentableFamily.IsClassifiedBy.exists_pairFunctor`: the functor to the quasicategory of
  pairs.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory Opposite Simplicial SimplicialNerve TauCeti SSet.InfinityOperad

namespace SSet.PresentableFamily

open QCat

attribute [local instance] uliftCategory

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} {S : PresentableFamily κ K}
  {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}

/-- The functor `D ↦ D^κ` on the undercategory of a vertex. -/
@[expose]
noncomputable def compactUnder (κ : Cardinal.{w}) (c : K _⦋0⦌)
    (Ψ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)) :
    uliftFunctor.{w + 2}.obj (cosliceModel K c : SSet.{w + 1}) ⟶ RexCardinal.{w, w + 1} κ :=
  uliftFunctor.{w + 2}.map (cosliceModelπ K c) ≫ Ψ ≫ (commAlgebrasIso _).hom ≫
    algebraFunctors.forget _ ≫ (RexTensor.underlyingIso.{w, w + 1} κ).inv

/-- **The functor to the quasicategory of pairs.** A classification of pairs of `κ`-compact objects
of the members descends from the category of simplices to the undercategory. -/
theorem IsClassifiedBy.exists_pairFunctor [K.Quasicategory] (hS : S.PreservesCompactObjects)
    {Ψ₀ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)}
    (h : S.IsClassifiedBy (Ψ₀ ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')))
    {c : K _⦋0⦌} {x y : S.CompactPoint (coneIndex c)}
    {Y : SSet.{w + 2}} [Y.Quasicategory] {r : Y ⟶ RexCardinal.{w, w + 1} κ} [LeftFibration r]
    {b : Y _⦋0⦌} (C : (compactPairs hS x y).Classification r b) :
    ∃ Ψ : uliftFunctor.{w + 2}.obj (cosliceModel K c : SSet.{w + 1}) ⟶ Y,
      EquivalentFunctors (SimplexIndex.lastVertex _ ≫ Ψ) C.functor ∧
        EquivalentFunctors (Ψ ≫ r) (compactUnder κ c Ψ₀) := by
  have hC : EquivalentFunctors (C.functor ≫ r)
      (SimplexIndex.lastVertex _ ≫ compactUnder κ c Ψ₀) := by
    have h₁ := ((h.equivalentFunctors_compactDiagram hS).comp_left
      (nerveMap.{w + 2, w + 2} (SimplexIndex.liftFunctor (SimplexIndex.cone c)))).comp_right
        (RexTensor.underlyingIso.{w, w + 1} κ).inv
    have h₂ := SimplexIndex.nerveMap_liftFunctor_comp_lastVertex
      (SimplexIndex.nerveMap_cone_comp_lastVertex c)
    have h₃ : (nerveMap.{w + 2, w + 2} (SimplexIndex.liftFunctor (SimplexIndex.cone c)) ≫
        SimplexIndex.lastVertex _ ≫ Ψ₀ ≫ (commAlgebrasIso _).hom ≫ algebraFunctors.forget _) ≫
          (RexTensor.underlyingIso.{w, w + 1} κ).inv =
        SimplexIndex.lastVertex _ ≫ compactUnder κ c Ψ₀ :=
      congrArg (· ≫ Ψ₀ ≫ (commAlgebrasIso _).hom ≫ algebraFunctors.forget _ ≫
        (RexTensor.underlyingIso.{w, w + 1} κ).inv) h₂
    have h₄ : (nerveMap.{w + 2, w + 2} (SimplexIndex.liftFunctor (SimplexIndex.cone c)) ≫
        nerveToSimplicialNerve (SimplexIndex.ofULift K ⋙ ULift.downFunctor ⋙ compactDiagram hS) ≫
          (RexTensor.underlyingIso.{w, w + 1} κ).hom) ≫
            (RexTensor.underlyingIso.{w, w + 1} κ).inv = C.functor ≫ r := by
      rw [C.functor_comp, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [h₃, h₄] at h₁
    exact h₁.symm
  obtain ⟨Ψ, hΨ⟩ := SimplexIndex.exists_equivalentFunctors_lastVertex_comp _ C.functor
    fun {l l'} f hf ↦ by
      refine (Edge.isEquivalence_map_iff_of_leftFibration r _).1 ?_
      exact (EquivalentFunctors.isEquivalence_map_iff hC (nerve.edgeMk f)).2
        (SimplexIndex.isEquivalence_map_lastVertex_comp _ _ f hf)
  exact ⟨Ψ, hΨ, SimplexIndex.equivalentFunctors_of_lastVertex_comp
    ((hΨ.comp_right r).trans hC)⟩

end SSet.PresentableFamily
