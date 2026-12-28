/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesianization.Kart
public import TauCeti.AlgebraicTopology.Quasicategory.Final
import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Coinitiality for direct images of upper sets

For a join-preserving map out of a finite poset, the map from an upper set into the upper
closure of its image has a right adjoint. In particular the induced map on nerves is coinitial,
as needed to reindex the pointwise limits of a cartesianization.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, Remarks 5.12 and 5.15.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Cartesianization MorphismProperty Simplicial

namespace SSet.Cartesianization

variable {P R : Type u} [PartialOrder P] [OrderTop P] [PartialOrder R] [OrderTop R]

/-- The elements of the upper set, presented as objects under it in the comma diagram. -/
abbrev Index (U : Shape P) := {x : P // U ≤ Shape.principal P x}

/-- The comparison from the nerve of an upper set to the pointwise comma shape. -/
noncomputable def indexIso (U : Shape P) :
    nerve (Index U) ≅ comma (principal P) (nerveEquiv.symm U) :=
  nerve.orderCommaIso (Shape.principal P).toOrderHom (nerveEquiv.symm U)

/-- The index comparison identifies the projection with the inclusion. -/
@[reassoc (attr := simp)]
lemma indexIso_hom_π (U : Shape P) :
    (indexIso U).hom ≫ comma.π _ _ =
      nerveMap (OrderEmbedding.subtype (fun x ↦ U ≤ Shape.principal P x)).monotone.functor :=
  nerve.orderCommaIso_hom_π (Shape.principal P).toOrderHom (nerveEquiv.symm U)

/-- Restrict a monotone map to an upper set, with codomain the upper closure of its image. -/
def indexMap (f : P →o R) (U : Shape P) : Index U →o Index (Shape.map f U) where
  toFun x := ⟨f x.val, (Shape.map f).monotone x.property |>.trans_eq (Shape.map_principal f _)⟩
  monotone' _ _ h := f.monotone h

/-- Direct image and the principal embeddings commute on nerves. -/
@[reassoc]
lemma principal_map (f : P →o R) :
    principal P ≫ nerveMap (Shape.map f).monotone.functor =
      nerveMap f.monotone.functor ≫ principal R := by
  refine nerve.hom_ext_of_preorder fun x ↦ ?_
  simp [principal]

/-- The map on comma simplicial sets induced by taking direct images. -/
noncomputable def reindexComma (f : P →o R) (U : Shape P) :
    comma (principal P) (nerveEquiv.symm U) ⟶
      comma (principal R) (nerveEquiv.symm (Shape.map f U)) :=
  (indexIso U).inv ≫ nerveMap (indexMap f U).monotone.functor ≫ (indexIso (Shape.map f U)).hom

/-- The comma projections intertwine reindexing with the original monotone map. -/
@[reassoc (attr := simp)]
lemma reindexComma_π (f : P →o R) (U : Shape P) :
    reindexComma f U ≫ comma.π _ _ =
      comma.π (principal P) (nerveEquiv.symm U) ≫ nerveMap f.monotone.functor := by
  erw [← cancel_epi (indexIso U).hom, reindexComma, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc,
    indexIso_hom_π, indexIso_hom_π_assoc]
  exact nerve.hom_ext_of_preorder fun x ↦ rfl

/-- Reindexing carries the tautological comma cone to the direct image of that cone. -/
@[reassoc (attr := simp)]
lemma map_reindexComma_coneMap (f : P →o R) (U : Shape P) :
    join.map (𝟙 _) (reindexComma f U) ≫ comma.coneMap _ _ =
      comma.coneMap (principal P) (nerveEquiv.symm U) ≫
        nerveMap (Shape.map f).monotone.functor := by
  refine nerve.join_hom_ext_of_preorder ?_ ?_
  · erw [join.inl_map_assoc, Category.id_comp, comma.inl_coneMap, comma.inl_coneMap_assoc,
      const_comp, nerveMap_app_nerveEquiv_symm]
    rfl
  · erw [join.inr_map_assoc, comma.inr_coneMap, comma.inr_coneMap_assoc, reindexComma_π_assoc,
      principal_map]

section

variable {P : Type u} [SemilatticeSup P] [OrderTop P] [Finite P]
    {R : Type u} [SemilatticeSup R] [OrderTop R]
    (f : P →o R) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (U : Shape P)

include hf

private lemma exists_greatest (y : Index (Shape.map f U)) :
    ∃ x : Index U, ∀ z, indexMap f U z ≤ y ↔ z ≤ x := by
  obtain ⟨a, ha, hay⟩ := Shape.mem_map_iff.mp (Shape.le_principal_iff.mp y.property)
  obtain ⟨x, hx⟩ := exists_maximal_of_wellFoundedGT (fun z ↦ z ∈ U.val ∧ f z ≤ y.val)
    ⟨a, ha, hay⟩
  refine ⟨⟨x, Shape.le_principal_iff.2 hx.1.1⟩, fun z ↦ ⟨fun h ↦ ?_, fun h ↦
    (f.monotone h).trans hx.1.2⟩⟩
  change z.val ≤ x
  exact (le_sup_right (a := x)).trans (hx.2
    ⟨U.val.upper le_sup_left hx.1.1, by rw [hf]; exact sup_le hx.1.2 h⟩ le_sup_left)

/-- Restricting a join-preserving map to an upper set gives a left adjoint. -/
theorem isLeftAdjoint_indexMap : (indexMap f U).monotone.functor.IsLeftAdjoint := by
  choose g hg using exists_greatest f hf U
  have h : GaloisConnection (indexMap f U) g := fun x y ↦ hg y x
  exact h.adjunction.isLeftAdjoint

/-- The nerve map from an upper set into its direct image is coinitial. -/
theorem isFinal_op_indexMap :
    IsFinal (opFunctor.map (nerveMap (indexMap f U).monotone.functor)) := by
  let F := (indexMap f U).monotone.functor
  have : F.IsLeftAdjoint := isLeftAdjoint_indexMap f hf U
  have := (Adjunction.ofIsLeftAdjoint F).op.isRightAdjoint
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (nerve.opIso (Index U)).hom),
    ← nerve.opIso_hom_naturality,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (nerve.opIso _).hom)]
  exact F.op.isFinal_nerveMap_of_isRightAdjoint

/-- The change of pointwise comma shape over direct image is coinitial. -/
theorem isFinal_op_reindexComma :
    IsFinal (opFunctor.map (reindexComma f U)) := by
  rw [reindexComma, opFunctor.map_comp, opFunctor.map_comp,
    isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _),
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact isFinal_op_indexMap f hf U

end

end SSet.Cartesianization
