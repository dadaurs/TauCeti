/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Cone
import TauCeti.AlgebraicTopology.SimplicialSet.OppositeCocone
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Colimits of left Kan extensions

Let `i : A ⟶ B` be the inclusion of a full subcategory of a quasicategory. A diagram `q : B ⟶ D` in
a quasicategory is a (pointwise) left Kan extension of its restriction to `A` if for every vertex
`b` of `B` the canonical cocone `SSet.leftComma.pointwiseCocone i b q`, with vertex `q b` and
indexed by `A ×_B B_{/b}`, is a colimit cocone. If moreover `q` and its restriction to `A` have
colimits, then a cocone under `q` is a colimit cocone exactly when its restriction to `A` is
(`SSet.coslice.isColimit_map_iff_of_isLeftKanExtension`).

These are the statements dual to those on right Kan extensions in
`TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Cone`, and
`SSet.leftComma.isColimit_pointwiseCocone_iff_isLimit_op` is the comparison.

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.3.2.2, Lemma 4.3.2.7 and Proposition 4.3.2.8, for a
  base that is a point.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {A B D : SSet.{u}}

namespace leftComma

variable (i : A ⟶ B) (b : B _⦋0⦌) (G : B ⟶ D)

/-- The pointwise cocone of a map `G : B ⟶ D` at a vertex `b`, along `i : A ⟶ B`: the image under
`G` of the tautological cocone of `A ×_B B_{/b}`. -/
noncomputable def pointwiseCocone : (coslice (π i b ≫ i ≫ G)) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨coconeMap i b ≫ G, inl_coconeMap_assoc i b G⟩

/-- The map underlying the pointwise cocone is the tautological cocone followed by `G`. -/
@[simp]
lemma objEquiv_pointwiseCocone_coe :
    (coslice.objEquiv (pointwiseCocone i b G)).val = coconeMap i b ≫ G := by
  rw [pointwiseCocone, Equiv.apply_symm_apply]

/-- The vertex of the pointwise cocone at `b` is the value at `b`. -/
lemma π_pointwiseCocone : (coslice.π _).app _ (pointwiseCocone i b G) = G.app _ b := by
  rw [coslice.π_app, objEquiv_pointwiseCocone_coe, inr_coconeMap_assoc, const_comp,
    yonedaEquiv_const]

/-- A pointwise cocone is a colimit cocone exactly when the pointwise cone of the opposite functor
is a limit cone. -/
theorem isColimit_pointwiseCocone_iff_isLimit_op :
    coslice.IsColimit _ (pointwiseCocone i b G) ↔
      slice.IsLimit _ (comma.pointwiseCone (opFunctor.map i) (B.opObjEquiv.symm b)
        (opFunctor.map G) rfl) := by
  rw [coslice.isColimit_iff_isLimit_op, ← slice.isLimit_map_iff_of_isIso
    (q := opFunctor.map (π i b ≫ i ≫ G)) (opIso i b).hom (𝟙 _)
      (by rw [Category.comp_id, opIso_hom_π_assoc, Functor.map_comp, Functor.map_comp])]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [coslice.objEquiv_opSliceIso_coe, slice.objEquiv_map_app_coe,
    comma.objEquiv_pointwiseCone_coe, objEquiv_pointwiseCocone_coe, Category.comp_id,
    Functor.map_comp]
  have h := congr($(map_opIso_hom_coneMap i b) ≫ opFunctor.map G)
  rw [Category.assoc, Category.assoc, Category.assoc] at h
  exact h.symm

end leftComma

namespace coslice

variable [Quasicategory B] [Quasicategory D] (i : A ⟶ B) [Mono i]
  (hi : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι i) {q : B ⟶ D}
  (hq : ∀ b, IsColimit _ (leftComma.pointwiseCocone i b q))

include hi hq

/-- **Colimits of left Kan extensions.** Let `i : A ⟶ B` be the inclusion of a full subcategory of a
quasicategory and `q : B ⟶ D` a diagram in a quasicategory which is a left Kan extension of its
restriction to `A`. If `q` and its restriction have colimits, then a cocone under `q` is a colimit
cocone exactly when its restriction to `A` is. -/
theorem isColimit_map_iff_of_isLeftKanExtension (h : ∃ c, IsColimit q c)
    (h' : ∃ d, IsColimit (i ≫ q) d) (c : (coslice q) _⦋0⦌) :
    IsColimit (i ≫ q) ((map i (𝟙 D) (by rw [Category.comp_id])).app _ c) ↔ IsColimit q c := by
  rw [isColimit_map_iff_isLimit_op i (𝟙 D) _ rfl (opFunctor.map_id D), isColimit_iff_isLimit_op]
  rw [exists_isColimit_iff_exists_isLimit_op] at h h'
  refine slice.isLimit_map_iff_of_isRightKanExtension (opFunctor.map i) (fun n ↦ ?_)
    (fun b ↦ ?_) h h' _
  · exact (hasLiftingProperty_boundary_ι_opFunctor_map_iff i (n + 1)).2 (hi n)
  · obtain ⟨b, rfl⟩ := B.opObjEquiv.symm.surjective b
    exact (leftComma.isColimit_pointwiseCocone_iff_isLimit_op i b q).1 (hq b)

end coslice

end SSet
