/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import TauCeti.AlgebraicTopology.Quasicategory.Localization.LastVertex
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Factorizations of functors from strict models of simplices

Let `Γ : N(C) ⟶ E` be a functor from an ordinary category to a simplicial set, and let `G` be a
functor from `C` to a category of models `M`. Suppose that every simplex of `E` has a model in `M`,
functorially in the category of simplices of `E`, and that the models of the simplices of `N(C)` are
compared with the images under `G` of the last vertices. Then every functor `Φ : N(M) ⟶ D` to a
quasicategory that inverts the comparison maps, and the maps between the models of simplices which
preserve the last vertex, induces a functor `R : E ⟶ D` whose restriction along `Γ` is equivalent to
the restriction of `Φ` along `G` (`SSet.exists_equivalentFunctors_of_simplexModel`). The functor `R`
is determined by its composite with the last vertex map
(`SSet.EquivalentFunctors.of_lastVertexMap_comp`).

This constructs functors out of a quasicategory of homotopy theoretic origin from functors on the
ordinary category of its strict models.

## References

* J. Lurie, *Kerodon*, Corollary 6.3.6.5 (tag 04JV).
-/

public section

open CategoryTheory Opposite Simplicial TauCeti.SSet

universe w

namespace SSet

variable {C M : Type (w + 1)} [Category.{w} C] [Category.{w} M] {E D : SSet.{w + 1}}

private lemma edgeMk_map_edge {A : Type (w + 1)} [Category.{0} A] (F : A ⥤ M) (Φ : nerve M ⟶ D)
    (f : ComposableArrows A 1) : ((nerve.edgeMk (F.map f.hom)).map Φ).edge =
      ((Edge.mk' (X := nerve A) f).map (nerveMapHetero.{0, w, w + 1} F ≫ Φ)).edge := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective f
  exact congrArg (Φ.app _) (nerve.edgeMk_map_nerveMapHetero_edge F f).symm

/-- Functors out of a simplicial set are determined by their composites with the last vertex map. -/
theorem EquivalentFunctors.of_lastVertexMap_comp {E D : SSet.{w}} [Quasicategory D] {R R' : E ⟶ D}
    (h : EquivalentFunctors (lastVertexMap.app E ≫ R) (lastVertexMap.app E ≫ R')) :
    EquivalentFunctors R R' :=
  ((isLocalization_lastVertexMap E).nonempty_iso_comp_iff _ _).1 h

/-- **Factorization through strict models of simplices.** -/
theorem exists_equivalentFunctors_of_simplexModel [Quasicategory D] (Γ : nerve C ⟶ E)
    (G : C ⥤ M) (Φ : nerve M ⟶ D) (F : E.Elementsᵒᵖ ⥤ M)
    (hF : ∀ ⦃x y : E.Elementsᵒᵖ⦄ (f : x ⟶ y),
      TauCeti.SimplexCategory.preservesTop f.unop.hom.unop →
        ((nerve.edgeMk (F.map f)).map Φ).IsEquivalence)
    (u : (NatTrans.mapElements Γ).op ⋙ F ⟶ nerve.lastObject C ⋙ G)
    (hu : ∀ x, ((nerve.edgeMk (u.app x)).map Φ).IsEquivalence) :
    ∃ R : E ⟶ D, EquivalentFunctors (Γ ≫ R) (nerveMap G ≫ Φ) ∧
      EquivalentFunctors (lastVertexMap.app E ≫ R) (nerveMapHetero.{0, w, w + 1} F ≫ Φ) := by
  obtain ⟨R, e, he⟩ := (isLocalization_lastVertexMap E).exists_factorization_up_to_equivalence
    (nerveMapHetero.{0, w, w + 1} F ≫ Φ) (fun f hf ↦
      (Edge.isEquivalence_iff_of_edge_eq (edgeMk_map_edge F Φ f)).1
        (hF (ComposableArrows.hom f) ((mem_lastVertexEdges_iff f).1 hf)))
  have h₁ : EquivalentFunctors (lastVertexMap.app E ≫ R) (nerveMapHetero.{0, w, w + 1} F ≫ Φ) :=
    EquivalentFunctors.iff_exists_edge.2 ⟨e, he⟩
  refine ⟨R, .of_lastVertexMap_comp ?_, h₁⟩
  have h₂ := h₁.comp_left (simplicesNerve.map Γ)
  have h₃ := HomotopyCategory.nonempty_iso_mk_nerveMapHetero_comp (L := Φ) (.rel _ _ ⟨u, hu⟩)
  have h₄ : lastVertexMap.app (nerve C) ≫ Γ ≫ R = simplicesNerve.map Γ ≫ lastVertexMap.app E ≫ R :=
    (lastVertexMap.naturality_assoc Γ R).symm
  refine (EquivalentFunctors.of_eq h₄).trans (h₂.trans ?_)
  have h₅ : simplicesNerve.map Γ ≫ nerveMapHetero.{0, w, w + 1} F ≫ Φ =
      nerveMapHetero.{0, w, w + 1} ((NatTrans.mapElements Γ).op ⋙ F) ≫ Φ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ) (nerveMap_comp_nerveMapHetero _ _))
  refine (EquivalentFunctors.of_eq h₅).trans (EquivalentFunctors.trans h₃ (.of_eq ?_))
  refine (congrArg (· ≫ Φ) (nerveMapHetero_comp_nerveMap _ _).symm).trans
    ((Category.assoc _ _ _).trans ?_)
  exact congrArg (· ≫ nerveMap G ≫ Φ) (nerve.lastVertexMap_app_nerve _).symm

end SSet
