/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AccessibleFunctor
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryPointwise
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits

/-!
# Extending maps from compact objects to compact functors

Let `S` be a quasicategory with fewer than `κ` nondegenerate simplices and `E` a `κ`-accessible
quasicategory with small colimits. The evaluation `Fun(S, E) ⟶ E` at a vertex `s` has a left
adjoint, which preserves `κ`-compact objects. So every map from a `κ`-compact object `y` to a value
`F s` factors through `N s` for a map `N ⟶ F` of functors, where `N` has compact values.

## Main result

* `SSet.exists_compact_extension`
-/

public section

universe w

open CategoryTheory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} {S E : SSet.{w + 1}} [S.Quasicategory] [E.Quasicategory]

/-- Every map from a `κ`-compact object to a value of a functor `F` factors through the value of a
functor with compact values over `F`. -/
theorem exists_compact_extension (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [HasColimitsOfSize.{w, w + 1} E] [IsCardinalAccessible E κ] (hS : HasCardinalLT S.N κ)
    (F : S ⟶ E) (s : S _⦋0⦌) {y : E _⦋0⦌} (hy : IsCardinalCompact y κ)
    (f : Edge y (F.app _ s)) :
    ∃ (N : S ⟶ E) (U : Homotopy N F) (η : Edge y (N.app _ s)),
      (∀ t, IsCardinalCompact (N.app _ t) κ) ∧
      homMk η ≫ homMk (U.component s) = homMk f := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} E κ
  have := isCardinalAccessible_ihom (D := E) hκ hκ' hS
  have : IsAccessible.{w} ((ihom S).obj E) := ⟨κ, this⟩
  have : IsPresentable.{w, w + 1} ((ihom S).obj E) := { }
  have : IsAccessible.{w} E := ⟨κ, inferInstance⟩
  have : IsPresentable.{w, w + 1} E := { }
  have := IsAccessible.isLocallySmall.{w} E
  have := IsPresentable.hasLimitsOfSize.{w, w + 1} (C := E)
  have : PreservesLimitsOfSize.{w, w + 1} (evalAt s E) :=
    preservesLimitsOfSize_evalAt.{w, w + 1} s
  obtain ⟨z, hz⟩ :=
    comma.exists_isInitialVertex_of_isCardinalCompact.{w, w + 1} κ (evalAt s E) y
  obtain ⟨v, hv, hv'⟩ := comma.exists_leg_edge_eq (i := evalAt s E) ((ihomObj₀Equiv S E).symm F)
    (f.ofEq rfl (evalAt_app_ihomObj₀Equiv_symm _ _).symm)
  obtain ⟨e⟩ := hz.nonempty_edge v
  let N := ihomObj₀Equiv S E ((comma.π _ _).app _ z)
  have hN : (comma.π _ _).app _ z = (ihomObj₀Equiv S E).symm N := (Equiv.symm_apply_apply _ _).symm
  have hN' : (evalAt s E).app _ ((comma.π _ _).app _ z) = N.app _ s := by
    rw [hN, evalAt_app_ihomObj₀Equiv_symm]
  refine ⟨N, ihomEdgeEquiv _ _ ((e.map (comma.π _ _)).ofEq hN hv), (comma.leg z).ofEq rfl hN', ?_,
    homMk_comp_homMk_eq_of_edge_eq (Edge.ofEq_edge _ rfl hN').symm ?_ ?_
      (homMk_comp_homMk (comma.legCompStruct e))⟩
  · have := hz.isCardinalCompact_of_comma (κ := κ)
    rw [hN, isCardinalCompact_ihom_iff hκ hκ' hS] at this
    simpa only [evalAt_app_ihomObj₀Equiv_symm] using this
  · rw [Homotopy.component_eq_ofEq_map_evalAt]
    refine Eq.trans ?_ (Edge.ofEq_edge _ _ _).symm
    rw [Edge.map_edge, Edge.map_edge]
    refine congrArg ((evalAt s E).app _) (Eq.trans ?_
      (congrArg (fun k : Edge _ _ ↦ k.edge) (Equiv.symm_apply_apply _ _).symm))
    exact (Edge.ofEq_edge (e.map (comma.π _ _)) hN hv).symm
  · exact hv'.trans (Edge.ofEq_edge f _ _)

end SSet
