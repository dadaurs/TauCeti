/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.BoxDiagram
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Gluing
public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Filtration

/-!
# Descent by simultaneous box diagrams

For each simplex in a filtration stage, interpolation gives a diagram on the
simultaneous boxes, supplemented by data on a boundary. A compatible choice
on the initial stage fixes the value of the desired extension there. Gluing
these data suffices to show that restriction of functor quasicategories to
the initial stage is a trivial fibration.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  proof of Theorem 5.1, diagram (5.13).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalClosed MorphismProperty Simplicial SSet SSet.diagramCore

universe u

namespace TauCeti.MarkedSSet.Box

open mapSharp

variable {B Q K L : SSet.{u}} [Q.Quasicategory] {A : B.Subcomplex}

/-- A family of partial diagrams on the boxes for the simplices of `K`, with
full diagrams over `L` and prescribed restriction `w` on the boundary. -/
structure Data (f : L ⟶ K) (A : B.Subcomplex) (w : K ⟶ (ihom (A : SSet)).obj Q) where
  /-- Spaces of choices of cartesianization. -/
  choices : K.Elements ⥤ SSet.{u}
  /-- Contractibility of the choices. -/
  contractible : ∀ x, IsWeaklyContractible (choices.obj x)
  /-- The interpolation on the boxes and on the boundary. -/
  partialDiagram : choices ⟶ Functor.Elements.π K ⋙ presheaf (prescribed A) (markEquivalences Q)
  /-- On the diagonal the boundary evaluation is independent of the choice. -/
  boundary : ∀ x, partialDiagram.app x ≫ (evaluate Q (boundaryDiagonal A)).app x.obj =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫
      ((sectionsEquiv K ((ihom (A : SSet)).obj Q)).symm w).app x
  /-- Distinguished choices over the initial stage. -/
  sectionMap : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ choices
  /-- The full diagram for those choices. -/
  full : (Functor.const L.Elements).obj Δ[0] ⟶
    f.mapElements ⋙ Functor.Elements.π K ⋙ presheaf (ambient B) (markEquivalences Q)
  /-- These diagrams restrict to the given partial diagrams. -/
  compatible : sectionMap ≫ Functor.whiskerLeft f.mapElements partialDiagram =
    full ≫ Functor.whiskerLeft f.mapElements
      (Functor.whiskerLeft (Functor.Elements.π K) (restrict (inclusion A) (markEquivalences Q)))

variable {f : L ⟶ K} {w : K ⟶ (ihom (A : SSet)).obj Q} (D : Data f A w)

/-- The map on the initial stage evaluated on the principal diagonal. -/
def Data.initial : L ⟶ (ihom B).obj Q :=
  sectionsEquiv L ((ihom B).obj Q) (D.full ≫ Functor.whiskerLeft f.mapElements
    (Functor.whiskerLeft (Functor.Elements.π K) (evaluate Q (fullDiagonal B))))

/-- Each simplex has a contractible space of choices equipped with extensions. -/
theorem Data.isWeaklyContractible (x : K.Elements) :
    IsWeaklyContractible ((extensions (inclusion A) D.partialDiagram).obj x) := by
  have := D.contractible x
  exact isWeaklyContractible_extensions _ _ _ (rlp_inclusion A Q _)

/-- Glue along one stage while preserving the initial stage and the boundary exactly. -/
theorem Data.exists_gluing [Mono f] :
    ∃ u : K ⟶ (ihom B).obj Q, f ≫ u = D.initial ∧ u ≫ (pre A.ι).app Q = w :=
  exists_gluing_of_extensions (inclusion A) A.ι (boundaryDiagonal A) (fullDiagonal B)
    (boundaryDiagonal_inclusion A) (rlp_inclusion A Q) D.contractible D.partialDiagram w
    D.boundary f D.sectionMap D.full D.compatible

/-- A countable exhaustion admitting box interpolations on each successive stage
induces a trivial fibration on functor quasicategories. -/
theorem rlp_of_filtration (W : ℕ →o K.Subcomplex) (hW : ⨆ n, W n = ⊤)
    (step : ∀ (n l : ℕ) (v : (W n : SSet) ⟶ (ihom Δ[l]).obj Q)
        (a : (W (n + 1) : SSet) ⟶ (ihom (∂Δ[l] : SSet)).obj Q),
      v ≫ (pre ∂Δ[l].ι).app Q = Subcomplex.homOfLE (W.monotone n.le_succ) ≫ a →
      ∃ D : Data (Subcomplex.homOfLE (W.monotone (Nat.zero_le (n + 1)))) ∂Δ[l] a,
        D.initial = Subcomplex.homOfLE (W.monotone (Nat.zero_le n)) ≫ v) :
    (monomorphisms SSet.{u}).rlp ((pre (W 0).ι).app Q) := by
  apply rlp_monomorphisms_pre_app_of_filtration W hW
  intro n l v a e
  obtain ⟨D, hD⟩ := step n l v a e
  obtain ⟨u, hu, hu'⟩ := D.exists_gluing
  exact ⟨u, hu.trans hD, hu'⟩

end TauCeti.MarkedSSet.Box
