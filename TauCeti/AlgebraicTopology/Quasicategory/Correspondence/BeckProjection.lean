/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckGrid
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapTwist

/-!
# Recovering a Cartesian grid from its transfer

Under the strict universal property of correspondences, transfer is
precomposition by the two endpoint projections. Each projection is
degreewise surjective. In particular the original grid can be recovered
in every degree, including its higher coherence simplices.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- Each ordinal embeds into its double with a retraction collapsing the
second copy to the last vertex of the first copy. -/
lemma firstHalf_section (m : SimplexCategory) :
    ∃ r : Double.ord m ⟶ m, firstHalf.app m ≫ r = 𝟙 m := by
  refine ⟨Double.combine (m := m) (n := m) id (fun _ ↦ Fin.last _)
    monotone_id antitone_const (fun _ _ ↦ Fin.le_last _), ?_⟩
  ext i : 3
  exact Double.combine_lo (m := m) (n := m) (a := id) (b := fun _ ↦ Fin.last _)
    (ha := monotone_id) (hb := antitone_const) (h := fun _ _ ↦ Fin.le_last _) i

instance (X : SSet.{u}) : Epi (twistedArrowProjection.app X) := by
  rw [NatTrans.epi_iff_epi_app]
  intro m
  obtain ⟨r, hr⟩ := firstHalf_section m.unop
  apply (epi_iff_surjective _).2
  intro x
  refine ⟨X.map r.op x, ?_⟩
  change X.map (firstHalf.app m.unop).op (X.map r.op x) = x
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, hr, op_id, X.map_id]
  rfl

instance (X : SSet.{u}) : Epi (upperProjection X) := by
  unfold upperProjection
  infer_instance

namespace IsGrid

/-- The lower endpoint in the covariant coordinate and the upper endpoint
in the reversed coordinate, read as an ordinary diagram in the target. -/
def projection (X Y : SSet.{u}) : twistedArrow.obj (X ⊗ Y.op) ⟶ X ⊗ Y :=
  twistedArrowProjection.app X ⊗ₘ ((twistedArrowOpIso Y).hom ≫ twistedArrowProjection.app Y)

instance (X Y : SSet.{u}) : Epi (projection X Y) := by
  rw [NatTrans.epi_iff_epi_app]
  intro m
  apply (epi_iff_surjective _).2
  rintro ⟨x, y⟩
  obtain ⟨u, hu⟩ := (epi_iff_surjective _).1
    ((NatTrans.epi_iff_epi_app (twistedArrowProjection.app X)).1 inferInstance m) x
  obtain ⟨v, hv⟩ := (epi_iff_surjective _).1
    ((NatTrans.epi_iff_epi_app ((twistedArrowOpIso Y).hom ≫
      twistedArrowProjection.app Y)).1 inferInstance m) y
  exact ⟨(u, v), Prod.ext hu hv⟩

lemma toTwistedArrow_transfer {s : X ⊗ Y ⟶ C} (h : IsGrid E s) :
    toTwistedArrow h.transfer = projection X Y ≫ s := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let y := opObjEquiv (X := Y) (n := op (Double.ord m.unop)) z.2
  let r := Double.chain.{u} (m := m.unop) (𝟙 (Double.ord m.unop))
  change s.app m (((yonedaEquiv.symm z.1).app m ((lower _).app m r)),
    ((yonedaEquiv.symm y).app m ((upper _).app m r))) =
    s.app m (X.map (firstHalf.app m.unop).op z.1, Y.map (firstHalf.app m.unop).op y)
  unfold r
  erw [yonedaEquiv_symm_app y, upper_chain_id]
  rfl

theorem transfer_injective {s t : X ⊗ Y ⟶ C} (hs : IsGrid E s) (ht : IsGrid E t) :
    hs.transfer = ht.transfer ↔ s = t := by
  constructor
  · intro e
    have h := congrArg toTwistedArrow e
    rw [toTwistedArrow_transfer, toTwistedArrow_transfer] at h
    exact (cancel_epi (projection X Y)).1 h
  · rintro rfl
    rfl

end IsGrid

end SSet.corr
