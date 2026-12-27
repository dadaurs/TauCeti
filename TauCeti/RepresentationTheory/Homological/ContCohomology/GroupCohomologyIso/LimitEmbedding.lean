/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Limits
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Limit projections as a closed embedding of coefficient groups

The projections identify a limit of Hausdorff topological representations
with the closed subgroup of compatible families in the unrestricted product.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits Topology

universe u v w t s

variable {k : Type u} [Ring k] [TopologicalSpace k] {G : Type v} [Monoid G]
  {J : Type t} [Category.{s} J] {F : J ⥤ TopRep.{w} k G} (c : Cone F)

/-- All the coefficient projections at once. -/
def coneProjections : c.pt.V →+ ∀ j, (F.obj j).V where
  toFun x j := (c.π.app j).hom x
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

@[simp]
theorem coneProjections_apply (x : c.pt.V) (j : J) :
    coneProjections c x j = (c.π.app j).hom x := (rfl)

variable {c} [UnivLE.{t, w}] (hc : IsLimit c)
include hc

theorem isEmbedding_coneProjections : IsEmbedding (coneProjections c) := by
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget _) hc)
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp
    (continuous_pi fun j ↦ (c.π.app j).hom.continuous)) ?_⟩,
    fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let T := TopologicalSpace.induced (coneProjections c) inferInstance
  have h : @Continuous c.pt.V c.pt.V T c.pt.hV3 id := by
    refine (continuous_iff_of_isLimit (Y := c.pt.V) (f := id) hc).mpr ?_
    intro j
    exact (continuous_apply (A := fun j ↦ (F.obj j).V) j).comp
      (continuous_induced_dom (f := coneProjections c))
  exact continuous_id_iff_le.mp h

theorem isClosedEmbedding_coneProjections [∀ j, T2Space (F.obj j).V] :
    IsClosedEmbedding (coneProjections c) := by
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget _) hc)
  refine ⟨isEmbedding_coneProjections hc, ?_⟩
  have h : Set.range (coneProjections c) =
      ⋂ (i : J) (j : J) (f : i ⟶ j), {x : ∀ j, (F.obj j).V | (F.map f).hom (x i) = x j} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩ i j f
      exact (e a).property f
    · intro hx
      let y : (F ⋙ forget _).sections := ⟨x, fun {i j} f ↦ hx i j f⟩
      exact ⟨e.symm y, funext fun j ↦
        Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget _) hc) y j⟩
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun f ↦
    isClosed_eq ((F.map f).hom.continuous.comp (continuous_apply i)) (continuous_apply j)

end TopRep
