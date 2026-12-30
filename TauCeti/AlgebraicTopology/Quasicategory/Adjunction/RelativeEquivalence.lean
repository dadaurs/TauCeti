/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Linear

/-!
# Relative adjunctions which are equivalences

A left adjoint relative to a base preserves coCartesian edges. If the unit and the counit are
equivalences, then so does the right adjoint.

## Main results

* `SSet.RelativeAdjunction.isCoCartesian_map_right`

## References

* J. Lurie, *Higher Algebra*, Proposition 7.3.2.6.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.RelativeAdjunction

open HomotopyCategory

variable {C D S : SSet.{u}} {p : C ⟶ S} {q : D ⟶ S} (A : RelativeAdjunction p q)

/-- The right adjoint of a relative equivalence preserves coCartesian edges. -/
theorem isCoCartesian_map_right [S.Quasicategory] [CoCartesianFibration p]
    [CoCartesianFibration q] (h : ∀ c, IsIso (A.zigzag c))
    (hη : ∀ c, Edge.IsEquivalence (A.unit.component c))
    (hε : ∀ d, Edge.IsEquivalence (A.counit.component d)) {x y : D _⦋0⦌} {e : D.Edge x y}
    (he : e.IsCoCartesian q) : (e.map A.right).IsCoCartesian p := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  obtain ⟨z, a, ha, hae⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p)
    ((e.map A.right).map p)
  obtain ⟨k, σ, hσ⟩ := ha.exists_compStruct (e.map A.right) hae.symm
  refine ha.of_compStruct (Edge.IsEquivalence.isCoCartesian ?_ p) σ
  -- The image of `e` under the comonad is coCartesian.
  have hLR : (e.map (A.right ≫ A.left)).IsCoCartesian q := by
    obtain ⟨d, hd⟩ := homMk_surjective (homMk (A.counit.component x) ≫ homMk (e.map (𝟙 D)))
    have hdc : d.IsCoCartesian q := ((hε x).isCoCartesian q).of_compStruct
      (he.of_edge_eq rfl) ((homMk_comp_homMk_eq_iff _ _ _).1 hd.symm).some
    exact hdc.left_of_compStruct (hε y) ((homMk_comp_homMk_eq_iff _ _ _).1
      ((A.counit.homMk_component_naturality e).trans hd.symm)).some
  have hk : (k.map A.left).IsCoCartesian q :=
    (A.isCoCartesian_map h ha).right_of_compStruct (hLR.of_edge_eq rfl) (σ.map A.left)
  have hkq : ((k.map A.left).map q).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (p.app _ z))
    refine .trans ?_ (congrArg (fun f ↦ f.app _ k.edge) A.left_comp).symm
    refine .trans ?_ (congrArg (p.app _) σ.d₀)
    refine .trans ?_ ((p.naturality_apply _ _).trans (congrArg (S.δ 0) hσ)).symm
    refine .trans ?_ (S.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).symm
    exact congrArg (S.σ 0) ((congrArg (p.app _) a.tgt_eq).symm.trans (p.naturality_apply _ _))
  have hk' := (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2 ⟨hk, hkq⟩
  have hk'' : (k.map (A.left ≫ A.right)).IsEquivalence := (hk'.map A.right).of_edge_eq rfl
  have hn := A.unit.homMk_component_naturality k
  have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hη z)
  have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hk''
  have h₃ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hη (A.right.app _ y))
  have h₄ : IsIso (homMk (k.map (𝟙 C)) ≫ homMk (A.unit.component (A.right.app _ y))) :=
    hn ▸ inferInstance
  have h₅ : IsIso (homMk (k.map (𝟙 C))) := IsIso.of_isIso_comp_right _
    (homMk (A.unit.component (A.right.app _ y)))
  exact ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 h₅).of_edge_eq rfl

end SSet.RelativeAdjunction
