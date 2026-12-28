/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Comma shapes for monotone maps

For `f : P →o Q` the simplicial comma construction under `q` is the nerve of the preorder
of elements `p` with `q ≤ f p`. The comparison commutes strictly with the projections.
-/

public section

universe u

open CategoryTheory SSet Simplicial

namespace CategoryTheory.nerve

variable {P Q : Type u} [Preorder P] [Preorder Q] (f : P →o Q) (b : (nerve Q) _⦋0⦌)

private lemma le_nerveEquiv_π (x : (comma (nerveMap f.monotone.functor) b) _⦋0⦌) :
    nerveEquiv b ≤ f (nerveEquiv ((comma.π _ _).app _ x)) := by
  let i := nerveMap f.monotone.functor
  have h := nerveEquiv_π_app_mem_upperBounds (const b : Δ[0] ⟶ nerve Q)
    ((comma.toCoslice i b).app _ x) (a := nerveEquiv b)
    ⟨Classical.arbitrary _, rfl⟩
  rw [← NatTrans.comp_app_apply, ← (comma.isPullback i b).w, NatTrans.comp_app_apply,
    nerveEquiv_nerveMap_app] at h
  exact h

private noncomputable def commaToOrder :
    comma (nerveMap f.monotone.functor) b ⟶ nerve {p : P // nerveEquiv b ≤ f p} :=
  homOfVertex (fun x ↦ ⟨_, le_nerveEquiv_π f b x⟩) fun _ _ e ↦ le_of_edge (comma.π _ _) e

private lemma commaToOrder_comp :
    commaToOrder f b ≫
      nerveMap (OrderEmbedding.subtype (fun p ↦ nerveEquiv b ≤ f p)).monotone.functor =
      comma.π _ _ := by
  refine hom_ext_of_preorder fun x ↦ ?_
  rw [NatTrans.comp_app_apply, nerveEquiv_nerveMap_app, commaToOrder, nerveEquiv_homOfVertex_app]
  rfl

private noncomputable def orderToCoslice :
    nerve {p : P // nerveEquiv b ≤ f p} ⟶ coslice (const b : Δ[0] ⟶ nerve Q) :=
  homOfVertex (fun x ↦ ⟨f (nerveEquiv x).val, by
    rintro _ ⟨k, rfl⟩
    exact (nerveEquiv x).property⟩) (fun _ _ e ↦ f.monotone (homEquiv e).le) ≫
      (upperBoundsCosliceIso _).hom

private lemma orderToCoslice_comp :
    orderToCoslice f b ≫ coslice.π _ =
      nerveMap (OrderEmbedding.subtype (fun p ↦ nerveEquiv b ≤ f p)).monotone.functor ≫
        nerveMap f.monotone.functor := by
  refine hom_ext_of_preorder fun x ↦ ?_
  rw [orderToCoslice, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
    coslice.π_app, nerveEquiv_yonedaEquiv_inr_comp_objEquiv_upperBoundsCosliceIso_hom_app_coe,
    nerveEquiv_homOfVertex_app, NatTrans.comp_app_apply, nerveEquiv_nerveMap_app,
    nerveEquiv_nerveMap_app]
  rfl

private noncomputable def orderToComma :
    nerve {p : P // nerveEquiv b ≤ f p} ⟶ comma (nerveMap f.monotone.functor) b :=
  (comma.isPullback _ _).lift _ (orderToCoslice f b) (orderToCoslice_comp f b).symm

private lemma orderToComma_π :
    orderToComma f b ≫ comma.π _ _ =
      nerveMap (OrderEmbedding.subtype (fun p ↦ nerveEquiv b ≤ f p)).monotone.functor :=
  (comma.isPullback _ _).lift_fst _ _ _

/-- The comma shape under a vertex of a preorder is the nerve of the inverse image of the
principal upper set. -/
noncomputable def orderCommaIso :
    nerve {p : P // nerveEquiv b ≤ f p} ≅ comma (nerveMap f.monotone.functor) b where
  hom := orderToComma f b
  inv := commaToOrder f b
  hom_inv_id := by
    rw [← cancel_mono (nerveMap (OrderEmbedding.subtype
      (fun p ↦ nerveEquiv b ≤ f p)).monotone.functor), Category.assoc, commaToOrder_comp,
      orderToComma_π, Category.id_comp]
  inv_hom_id := by
    have h : (commaToOrder f b ≫ orderToComma f b) ≫ comma.π _ _ =
        𝟙 _ ≫ comma.π _ _ := by
      rw [Category.assoc, orderToComma_π, commaToOrder_comp, Category.id_comp]
    refine comma.hom_ext h (join_hom_ext_of_preorder ?_ ?_)
    · simp
    · rw [join.inr_map_assoc, comma.inr_coneMap, join.inr_map_assoc, comma.inr_coneMap,
        ← Category.assoc, h, Category.assoc]

/-- Under the comparison the comma projection forgets the inequality. -/
@[reassoc (attr := simp)]
lemma orderCommaIso_hom_π :
    (orderCommaIso f b).hom ≫ comma.π _ _ =
      nerveMap (OrderEmbedding.subtype (fun p ↦ nerveEquiv b ≤ f p)).monotone.functor :=
  orderToComma_π f b

end CategoryTheory.nerve
