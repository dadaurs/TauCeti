/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

/-!
# The cone opposite to a cocone

The coslice `C_{p/}` is the opposite of the slice `Cᵒᵖ_{/pᵒᵖ}`, so a cocone under `p : K ⟶ C` gives
a cone over `pᵒᵖ` in `Cᵒᵖ`. We show that the map `Δ[0] ⋆ Kᵒᵖ ⟶ Cᵒᵖ` underlying the latter is the
opposite of the map `K ⋆ Δ[0] ⟶ C` underlying the former, through the isomorphism
`(K ⋆ Δ[0])ᵒᵖ ≅ Δ[0]ᵒᵖ ⋆ Kᵒᵖ` (`SSet.coslice.objEquiv_opSliceIso_coe`).
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet.coslice

variable {C K : SSet.{u}}

private lemma objEquiv_opSliceIso_coe_aux (p : K ⟶ join K Δ[0]) (hp : p = join.inl K Δ[0])
    (c : (coslice p) _⦋0⦌) (hc : (objEquiv c).val = 𝟙 _) :
    (slice.objEquiv ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c))).val =
      join.map (stdSimplex.opIso ⦋0⦌).inv (𝟙 _) ≫ (join.opIso K Δ[0]).inv := by
  subst hp
  let d := (slice (opFunctor.map (join.inl K Δ[0]))).opObjEquiv ((opSliceIso _).hom.app _ c)
  have hd : (slice.π _).app _ d = (join K Δ[0]).opObjEquiv.symm ((π _).app _ c) := by
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app (opSliceIso_inv_comp_π (join.inl K Δ[0])) (op ⦋0⦌))
      ((opSliceIso _).hom.app _ c)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply] at this
    rw [this]
    rfl
  rw [Iso.eq_comp_inv]
  have hl : join.inl _ _ ≫ (slice.objEquiv d).val ≫ (join.opIso K Δ[0]).hom =
      (stdSimplex.opIso ⦋0⦌).inv ≫ join.inl _ _ := by
    have h : join.inl _ _ ≫ (slice.objEquiv d).val =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (join.inr K Δ[0]) := by
      apply yonedaEquiv.injective
      rw [← slice.π_app, hd, π_app, hc, Category.comp_id, ← Equiv.symm_apply_eq,
        ← stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm, Equiv.symm_apply_apply]
    rw [reassoc_of% h, join.opFunctor_map_inr_comp_opIso_hom]
  have hr : join.inr _ _ ≫ (slice.objEquiv d).val ≫ (join.opIso K Δ[0]).hom = join.inr _ _ := by
    rw [reassoc_of% (slice.objEquiv d).property, join.opFunctor_map_inl_comp_opIso_hom]
  refine join.hom_ext_of_comp_π (join.hom_ext_stdSimplex ?_ ?_) ?_ ?_
  · rw [Category.assoc, reassoc_of% hl, join.inl_π, join.inl_π, comp_const]
  · rw [Category.assoc, reassoc_of% hr, join.inr_π, join.inr_π]
  · rw [hl, join.inl_map]
  · rw [hr, join.inr_map, Category.id_comp]

/-- The map underlying the cone in `Cᵒᵖ` opposite to a cocone in `C` is the opposite of the map
underlying the cocone. -/
lemma objEquiv_opSliceIso_coe {p : K ⟶ C} (c : (coslice p) _⦋0⦌) :
    (slice.objEquiv ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c))).val =
      join.map (stdSimplex.opIso ⦋0⦌).inv (𝟙 _) ≫ (join.opIso K Δ[0]).inv ≫
        opFunctor.map (objEquiv c).val := by
  let c₀ : (coslice (join.inl K Δ[0])) _⦋0⦌ := objEquiv.symm ⟨𝟙 _, Category.comp_id _⟩
  have h : 𝟙 K ≫ join.inl K Δ[0] ≫ (objEquiv c).val = p := by
    rw [Category.id_comp]
    exact (objEquiv c).property
  have hc : c = (map (𝟙 K) (objEquiv c).val h).app _ c₀ := by
    refine objEquiv.injective (Subtype.ext ?_)
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      Category.id_comp]
  have e := congr_arg (fun f ↦ f.app _ ((opSliceIso _).hom.app _ c₀))
    (opSliceIso_inv_comp_map (𝟙 K) (objEquiv c).val h (opFunctor.map_id K) rfl)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply] at e
  have e' : (slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c) =
      (slice.map (𝟙 _) (opFunctor.map (objEquiv c).val) (by simp [← h])).app _
        ((slice (opFunctor.map (join.inl K Δ[0]))).opObjEquiv ((opSliceIso _).hom.app _ c₀)) := by
    conv_lhs => rw [hc, e]
    rw [Iso.inv_hom_id_app_apply, opFunctor_map, Equiv.apply_symm_apply]
  rw [e', slice.objEquiv_map_app_coe, join.map_id, Category.id_comp,
    objEquiv_opSliceIso_coe_aux _ rfl _ (by rw [Equiv.apply_symm_apply]), Category.assoc]

end SSet.coslice
