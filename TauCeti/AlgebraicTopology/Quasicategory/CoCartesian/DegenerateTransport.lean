/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModelBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors

/-!
# Transport along degenerate edges

CoCartesian transport along a degenerate edge is equivalent to the identity. Hence the maps of the
strict model of a coCartesian fibration that lie over degenerate edges are categorical equivalences.

## Main definitions

* `SSet.CoCartesianTransport.id`: the identity, as a transport along a degenerate edge.

## Main results

* `SSet.CoCartesianTransport.isCategoricalEquivalence_of_mem_degenerate`
* `SSet.strictModelAlong.isCategoricalEquivalence_map_of_mem_degenerate`

## References

* J. Lurie, *Higher Topos Theory*, §2.4.2 and §3.3.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

namespace CoCartesianTransport

variable (p) in
/-- The identity of a fibre is a transport along the degenerate edge. -/
@[expose]
noncomputable def id [InnerFibration p] [Quasicategory S] (s : S _⦋0⦌) :
    CoCartesianTransport p (Edge.id s) :=
  have := quasicategory_of_innerFibration p
  { functor := 𝟙 _
    homotopy := fst _ _ ≫ (fiber p s).ι
    ι₀_homotopy := by simp
    ι₁_homotopy := by simp
    homotopy_comp := by
      refine (Category.assoc _ _ _).trans ?_
      rw [fiber.ι_comp, comp_const]
      rw [← yonedaEquiv_const_one, Equiv.symm_apply_apply, comp_const]
    isCoCartesian x := by
      refine ((Edge.isEquivalence_id x.val).isCoCartesian p).of_edge_eq ?_
      rw [lift_fst_assoc, const_comp, yonedaEquiv_const_one]
      rfl }

/-- **Transport along a degenerate edge is an equivalence.** -/
theorem isCategoricalEquivalence_of_mem_degenerate [InnerFibration p] [Quasicategory S]
    {s t : S _⦋0⦌} {e : Edge s t} (he : e.edge ∈ S.degenerate 1) (T : CoCartesianTransport p e) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber p t, inferInstance⟩) (ObjectProperty.homMk T.functor) := by
  obtain ⟨x, hx⟩ : ∃ x, S.σ 0 x = e.edge := by
    simpa [SSet.degenerate_eq_iUnion_range_σ] using he
  obtain rfl : x = s := by
    rw [← e.src_eq, ← hx]
    exact (SSet.δ_comp_σ_succ_apply (S := S) (0 : Fin 1) x).symm
  obtain rfl : x = t := by
    rw [← e.tgt_eq, ← hx]
    exact (SSet.δ_comp_σ_self_apply (S := S) (0 : Fin 1) x).symm
  obtain rfl : e = Edge.id x := Edge.ext (hx.symm.trans (Edge.id_edge x).symm)
  obtain ⟨α, hα⟩ := exists_isEquivalence (id p x) T
  let F : QCat.{u} := ⟨fiber p x, inferInstance⟩
  exact (@QCat.IsCategoricalEquivalence.of_isIso F F (𝟙 F) (IsIso.id F)).of_isEquivalence α hα

end CoCartesianTransport

namespace strictModelAlong

variable {C : Type u} [SmallCategory C]

/-- The maps of the strict model over degenerate edges are categorical equivalences. -/
theorem isCategoricalEquivalence_map_of_mem_degenerate [Quasicategory S] [CoCartesianFibration p]
    (φ : nerve C ⟶ S) {c c' : C} (f : c ⟶ c')
    (hf : ((nerve.edgeMk f).map φ).edge ∈ S.degenerate 1) : QCat.IsCategoricalEquivalence
      (X := ⟨(strictModelAlong p φ).obj c, inferInstance⟩)
      (Y := ⟨(strictModelAlong p φ).obj c', inferInstance⟩)
        (ObjectProperty.homMk ((strictModelAlong p φ).map f)) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p ((nerve.edgeMk f).map φ)
  obtain ⟨α, hα⟩ := exists_isEquivalence_map_eval p φ f T
  have h₁ := (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨(strictModelAlong p φ).obj c, inferInstance⟩) (Y := ⟨fiber p _, inferInstance⟩)
      (p := ObjectProperty.homMk (eval p φ c)) (rlp_eval p φ c)).comp
        (T.isCategoricalEquivalence_of_mem_degenerate hf)
  exact .of_comp_right (.of_rlp_monomorphisms
    (X := ⟨(strictModelAlong p φ).obj c', inferInstance⟩) (Y := ⟨fiber p _, inferInstance⟩)
      (p := ObjectProperty.homMk (eval p φ c')) (rlp_eval p φ c')) (h₁.of_isEquivalence α hα)

end strictModelAlong

end SSet

end
