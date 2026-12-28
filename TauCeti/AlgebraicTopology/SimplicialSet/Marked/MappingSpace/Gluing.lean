/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.StrictGluing
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Evaluation

/-!
# Gluing by extensions of marked diagrams

The upper square of Liu–Zheng (5.13) replaces an objectwise weakly contractible
space of choices by the space of choices equipped with extensions. The lower
square guarantees that evaluation on the diagonal preserves the prescribed
boundary. A compatible system of extensions on a subcomplex fixes the glued
map there strictly.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 5.1, diagram (5.13) and Proposition 2.14.
-/

open CategoryTheory MonoidalCategory MonoidalClosed MorphismProperty Simplicial
  SSet SSet.diagramCore

universe u

namespace TauCeti.MarkedSSet.mapSharp

variable {H D : SimplexCategory ⥤ MarkedSSet.{u}} {A B Q K L : SSet.{u}} [Q.Quasicategory]
    {N : K.Elements ⥤ SSet.{u}}

/-- Extend a marked diagram over each simplex, and glue their evaluations
along the diagonal, preserving both restrictions strictly. -/
public theorem exists_gluing_of_extensions
    (i : H ⟶ D) (j : A ⟶ B) [Mono j]
    (a : simplexProduct A ⟶ H) (b : simplexProduct B ⟶ D)
    (e : a ≫ i = simplexProductMap j ≫ b)
    (hi : ∀ n, (monomorphisms SSet.{u}).rlp (precomp (i.app n) (markEquivalences Q)))
    (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (h : N ⟶ Functor.Elements.π K ⋙ presheaf H (markEquivalences Q))
    (w : K ⟶ (ihom A).obj Q)
    (hw : ∀ x, h.app x ≫ (evaluate Q a).app x.obj =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ ((sectionsEquiv K ((ihom A).obj Q)).symm w).app x)
    (f : L ⟶ K) [Mono f]
    (s : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ N)
    (t : (Functor.const L.Elements).obj Δ[0] ⟶
      f.mapElements ⋙ Functor.Elements.π K ⋙ presheaf D (markEquivalences Q))
    (ht : s ≫ Functor.whiskerLeft f.mapElements h =
      t ≫ Functor.whiskerLeft f.mapElements
        (Functor.whiskerLeft (Functor.Elements.π K) (restrict i (markEquivalences Q)))) :
    ∃ u : K ⟶ (ihom B).obj Q, f ≫ u = sectionsEquiv L ((ihom B).obj Q)
        (t ≫ Functor.whiskerLeft f.mapElements
          (Functor.whiskerLeft (Functor.Elements.π K) (evaluate Q b))) ∧
      u ≫ (pre j).app Q = w := by
  let Φ := extendedDiagram i h ≫ Functor.whiskerLeft (Functor.Elements.π K) (evaluate Q b)
  have hE (x : K.Elements) : IsWeaklyContractible ((extensions i h).obj x) := by
    have := hN x
    exact isWeaklyContractible_extensions i h x (hi _)
  have hΦ (x : K.Elements) : Φ.app x ≫ (mapTarget ((pre j).app Q)).app x.obj =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ ((sectionsEquiv K ((ihom A).obj Q)).symm w).app x := by
    have he := congr_app (evaluate_mapTarget Q i j a b e) x.obj
    have hc := congr_app (extendedDiagram_restrict i h) x
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at he hc
    change ((extendedDiagram i h).app x ≫ (evaluate Q b).app x.obj) ≫ _ = _
    erw [Category.assoc, he, ← Category.assoc, hc, Category.assoc, hw x,
      ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        ((forgetExtension i h).app x ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]
  obtain ⟨u, hu, hu'⟩ := exists_gluing_pre_comp_eq j f hE Φ w hΦ
    (liftExtension i h f.mapElements s t ht)
  refine ⟨u, ?_, hu'⟩
  rw [hu]
  unfold Φ
  rw [Functor.whiskerLeft_comp, liftExtension_extendedDiagram_assoc]

end TauCeti.MarkedSSet.mapSharp
