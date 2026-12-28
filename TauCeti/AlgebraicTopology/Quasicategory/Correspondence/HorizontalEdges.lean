/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapTwist
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramTransport
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Horizontal edges of the right twisted arrows

Mark the edges coming from inclusions of intervals with fixed upper
endpoint. The upper projection collapses these edges. Inverting this
marking is exactly the admissibility condition for the minimal setup,
since the Cartesian rectangle condition follows from the equivalences.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

open spanAnima (run)

variable {X Y C : SSet.{u}} {n : SimplexCategory}

/-- The upper projection is natural in arbitrary simplicial sets. -/
@[reassoc]
lemma upperProjection_naturality (f : X ⟶ Y) :
    twistedArrow.map f ≫ upperProjection Y = upperProjection X ≫ opFunctor.map f := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply opObjEquiv.injective
  exact (f.naturality_apply (SimplexCategory.rev.map (firstHalf.app m.unop)).op x).symm

lemma run_upperProjection (x : X.obj (op n)) :
    run x ≫ upperProjection X =
      upper n ≫ (stdSimplex.opIso n).inv ≫ opFunctor.map (yonedaEquiv.symm x) := by
  unfold spanAnima.run
  rw [Category.assoc, upperProjection_naturality, ← Category.assoc, upperProjection_stdSimplex,
    Category.assoc]

/-- The set of all images of horizontal edges of the interval posets. -/
def horizontalEdges (X : SSet.{u}) : Set ((twistedArrow.obj X) _⦋1⦌) :=
  {w | ∃ (n : SimplexCategory) (x : X.obj (op n)) (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1))
    (h : a.toOrderHom 1 ≤ j), yonedaEquiv (horizontal a j h ≫ run x) = w}

lemma horizontalEdges_map (f : X ⟶ Y) :
    Set.MapsTo ((twistedArrow.map f).app (op ⦋1⦌)) (horizontalEdges X) (horizontalEdges Y) := by
  rintro _ ⟨n, x, a, j, h, rfl⟩
  refine ⟨n, f.app _ x, a, j, h, ?_⟩
  unfold spanAnima.run
  rw [← yonedaEquiv_comp, ← yonedaEquiv_symm_comp, twistedArrow.map_comp,
    Category.assoc, Category.assoc]

lemma upperProjection_horizontal {w : (twistedArrow.obj X) _⦋1⦌} (h : w ∈ horizontalEdges X) :
    ∃ x : X.op _⦋0⦌, (upperProjection X).app _ w = X.op.σ 0 x := by
  obtain ⟨n, x, a, j, h, rfl⟩ := h
  rw [← yonedaEquiv_comp, Category.assoc, run_upperProjection, horizontal_upper_assoc,
    const_comp, ← σ_zero_eq_yonedaEquiv_const]
  exact ⟨_, rfl⟩

lemma edgeFst_rect (a b : ⦋1⦌ ⟶ n) (h : a.toOrderHom 1 ≤ b.toOrderHom 0)
    (i : Fin 2) (f : shape.obj n ⟶ C) :
    (square.edgeFst (rect a b h ≫ f) i).edge =
      yonedaEquiv (horizontal a (b.toOrderHom i.rev)
        (h.trans (b.toOrderHom.monotone (Fin.zero_le _))) ≫ f) := by
  rw [square.edgeFst_edge]
  rfl

lemma isAdmissible_core_iff [Quasicategory C] (g : twistedArrow.obj X ⟶ C) :
    IsAdmissible (C.core.obj (op ⦋1⦌)) g ↔ Inverts (horizontalEdges X) g := by
  constructor
  · rintro h _ ⟨n, x, a, j, ha, rfl⟩
    rw [← yonedaEquiv_comp]
    exact (Edge.edge_mem_core_iff _).1 ((h n x).mem a j ha)
  · intro h n x
    have he (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (ha : a.toOrderHom 1 ≤ j) :
        (Edge.mk' (yonedaEquiv (horizontal a j ha ≫ diagram g x))).IsEquivalence := by
      have hw := h _ ⟨n, x, a, j, ha, rfl⟩
      rw [← yonedaEquiv_comp] at hw
      exact hw
    refine ⟨fun a j ha ↦ (Edge.edge_mem_core_iff _).2 (he a j ha), ?_⟩
    intro a b hab
    have ht (i : Fin 2) : (square.edgeFst (rect a b hab ≫ diagram g x) i).IsEquivalence := by
      rw [← Edge.isEquivalence_mk'_edge_iff, edgeFst_rect]
      exact he _ _ _
    exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (ht 1)).mpr (ht 0)

end SSet.corr
