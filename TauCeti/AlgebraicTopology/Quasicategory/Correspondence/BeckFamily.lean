/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckTriangle
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Diagram

/-!
# Beck–Chevalley for coherent families

An arbitrarily indexed diagram of grids in a geometric setup is a grid
in the geometric setup of diagrams. The resulting transfer is a single
diagram in the correspondences of the functor quasicategory. It recovers
the transfer of each grid under evaluation and is compatible with changes
of index and morphisms of geometric setups.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.IsGrid

variable {A B C D X Y : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  {F : Set (D _⦋1⦌)} {s : X ⊗ Y ⟶ (ihom A).obj C}

/-- Grid conditions can be checked pointwise in an arbitrary simplicial family. -/
theorem of_evalAt (h : ∀ a : A _⦋0⦌, IsGrid E (s ≫ evalAt a C)) :
    IsGrid (diagramEdges A E) s where
  mem x y := mem_pointwiseEdges.mpr fun a ↦ by
    have hw := (h a).mem x y
    rw [← Category.assoc, yonedaEquiv_comp] at hw
    exact hw
  cartesian x y := isPullbackSquare_of_forall_evalAt fun a ↦ by
    rw [Category.assoc]
    exact (h a).cartesian _ _

lemma iff_forall_evalAt (hE : IsGeometricSetup C E) :
    IsGrid (diagramEdges A E) s ↔ ∀ a : A _⦋0⦌, IsGrid E (s ≫ evalAt a C) :=
  ⟨fun h a ↦ h.postcomp (hE.evalAt a), of_evalAt⟩

/-- Evaluation of a coherent transfer gives exactly the corresponding transfer. -/
lemma transfer_evalAt (h : IsGrid (diagramEdges A E) s) (hE : IsGeometricSetup C E)
    (a : A _⦋0⦌) :
    h.transfer ≫ map (hE.evalAt a) = ((iff_forall_evalAt hE).mp h a).transfer := rfl

/-- After reindexing by a map of parameters, evaluation gives precisely the
transfer at the image vertex. -/
lemma transfer_reindex_evalAt (h : IsGrid (diagramEdges A E) s) (hE : IsGeometricSetup C E)
    (f : B ⟶ A) (b : B _⦋0⦌) :
    h.transfer ≫ map (hE.pre_app f) ≫ map (hE.evalAt b) =
      h.transfer ≫ map (hE.evalAt (f.app _ b)) := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  change ((h.transfer.app d z).val ≫ (pre f).app C) ≫ evalAt b C =
    (h.transfer.app d z).val ≫ evalAt (f.app _ b) C
  rw [Category.assoc, pre_app_comp_evalAt]

/-- Postcomposition of the family commutes with evaluation as a diagram of
correspondences, including all higher simplices. -/
lemma transfer_ihom_map_evalAt [Quasicategory D] (h : IsGrid (diagramEdges A E) s)
    (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F) {f : C ⟶ D}
    (hf : IsGeometricSetupHom E F f) (a : A _⦋0⦌) :
    h.transfer ≫ map (hE.ihom_map A hf) ≫ map (hF.evalAt a) =
      h.transfer ≫ map (hE.evalAt a) ≫ map hf := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  change ((h.transfer.app d z).val ≫ (ihom A).map f) ≫ evalAt a D =
    ((h.transfer.app d z).val ≫ evalAt a C) ≫ f
  rw [Category.assoc, ihom_map_evalAt, Category.assoc]

variable {p : Δ[1] ⊗ Δ[1] ⟶ (ihom A).obj C}

/-- A family of Cartesian squares with admissible components gives a grid in
the category of diagrams, without any conditions on arrows of the index A. -/
theorem of_pointwise_square (hE : IsGeometricSetup C E)
    (hp : ∀ a : A _⦋0⦌, IsPullbackSquare (p ≫ evalAt a C))
    (he : ∀ a : A _⦋0⦌, (square.edgeFst (p ≫ evalAt a C) 1).edge ∈ E) :
    IsGrid (diagramEdges A E) p :=
  of_evalAt fun a ↦ (square_iff hE).mpr ⟨hp a, he a⟩

lemma beckChevalley_evalAt (h : IsGrid (diagramEdges A E) p) (hE : IsGeometricSetup C E)
    (a : A _⦋0⦌) :
    h.beckChevalley ≫ map (hE.evalAt a) = ((iff_forall_evalAt hE).mp h a).beckChevalley :=
  (beckChevalley_postcomp h (hE.evalAt a)).symm

/-- A fixed family of admissible cospans admits a coherent family of pullbacks,
with a Beck–Chevalley witness specializing to the canonical witness at every object. -/
theorem exists_beckChevalley (hE : IsGeometricSetup C E)
    (q : (Λ[2, 2] : SSet.{u}) ⟶ (ihom A).obj C)
    (hq : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ diagramEdges A E) :
    ∃ p : Δ[1] ⊗ Δ[1] ⟶ (ihom A).obj C, square.cospan p = q ∧
      ∃ h : IsGrid (diagramEdges A E) p, ∀ a : A _⦋0⦌,
        h.beckChevalley ≫ map (hE.evalAt a) = (h.postcomp (hE.evalAt a)).beckChevalley := by
  obtain ⟨p, hp, hs⟩ := (hE.diagram A).exists_isPullbackSquare q hq
  have he : (square.edgeFst p 1).edge ∈ diagramEdges A E := by
    rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hp]
    exact hq
  let h := (square_iff (hE.diagram A)).mpr ⟨hs, he⟩
  exact ⟨p, hp, h, h.beckChevalley_evalAt hE⟩

end SSet.corr.IsGrid
