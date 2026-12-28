/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Equivalence at the apex of a cone

A transformation of limit cones which is an equivalence on the base is also an
equivalence at the apex. Restricting the cylinder of the extended diagram gives a
cone on the cylinder of its base and an edge over the component at the apex. The
two end restrictions on cones are trivial fibrations, so this edge joins two
terminal objects. The result for colimits follows by passing to opposites.
-/

public section

open CategoryTheory MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {K C D : SSet.{u}} [D.Quasicategory]

namespace slice

/-- A map of limit cones is an equivalence at the apex if it is one on the base. -/
theorem IsLimit.isEquivalence_component {p q : K ⟶ D}
    {c : (slice p) _⦋0⦌} {d : (slice q) _⦋0⦌} (hc : IsLimit p c) (hd : IsLimit q d)
    (H : Homotopy (objEquiv c).val (objEquiv d).val)
    (h : ∀ k, (H.component ((join.inr _ _).app _ k)).IsEquivalence)
    (v : Δ[0] _⦋0⦌) : (H.component ((join.inl _ _).app _ v)).IsEquivalence := by
  let J := H.precomp (join.inr _ _)
  let t : (slice J.h) _⦋0⦌ := objEquiv.symm ⟨join.rightCylinder Δ[0] K ≫ H.h, by
    rw [join.inr_rightCylinder_assoc, Homotopy.precomp_h]⟩
  have h₀ : ι₀ ≫ J.h ≫ 𝟙 D = p := by rw [Category.comp_id, J.h₀]; exact (objEquiv c).property
  have h₁ : ι₁ ≫ J.h ≫ 𝟙 D = q := by rw [Category.comp_id, J.h₁]; exact (objEquiv d).property
  have ht : IsTerminalVertex t := by
    have hrlp : (monomorphisms SSet.{u}).rlp (map ι₀ (𝟙 D) h₀) :=
      (map_mem_iff _ _ _).2 (rlp_map_of_leftAnodyneExtensions _ (leftAnodyneExtensions_ι₀ _))
    rw [← isTerminalVertex_iff_of_rlp_monomorphisms hrlp, ← isLimit_iff]
    apply hc.of_val_eq
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, Category.comp_id,
      join.map_id_ι₀_rightCylinder_assoc, H.h₀]
  let b := (map ι₁ (𝟙 D) h₁).app _ t
  have hb : IsLimit q b := by
    have hrlp : (monomorphisms SSet.{u}).rlp (map ι₁ (𝟙 D) h₁) := by
      apply (map_mem_iff _ _ _).2
      apply (map_mem_iff _ ι₁ (by rw [Category.comp_id, J.h₁])).1
      exact J.rlp_slice_map_ι₁ fun k ↦ by rw [Homotopy.component_precomp]; exact h k
    exact (isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hrlp t).2 ht)
  let L : Homotopy (yonedaEquiv.symm b) (yonedaEquiv.symm d) := Homotopy.mk'
    (homEquiv.symm ⟨join.leftCylinder Δ[0] K ≫ H.h, by
      rw [join.inr_leftCylinder_assoc, H.h₁]; exact (objEquiv d).property⟩)
    (by
      apply hom_ext
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, join.map_ι₀_id_leftCylinder_assoc,
        ← objEquiv_apply, objEquiv_map_app_coe, Equiv.apply_symm_apply, Category.comp_id,
        join.map_id_ι₁_rightCylinder_assoc])
    (by
      apply hom_ext
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, join.map_ι₁_id_leftCylinder_assoc,
        H.h₁, objEquiv_apply])
  have he (a : (slice q) _⦋0⦌) : (yonedaEquiv.symm a).app _ v = a := by
    obtain rfl : v = yonedaEquiv (𝟙 Δ[0]) :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hl := hb.isEquivalence hd ((L.component v).ofEq (he b) (he d))
  replace hl := (Edge.isEquivalence_ofEq_iff _ _).1 hl
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (hl.map (π q))
  rw [Homotopy.component_edge, Edge.map_edge, Homotopy.component_edge,
    ← yonedaEquiv_comp, Category.assoc, comp_π, Homotopy.mk'_h, Equiv.apply_symm_apply,
    join.inl_leftCylinder_assoc, lift_whiskerRight_assoc, const_comp]

end slice

namespace Homotopy

variable {p : K ⟶ C} {q r : K ⟶ D} {f g : C ⟶ D}

/-- If two functors take a cone to limit cones, a natural transformation between
them is invertible at the cone point as soon as it is invertible on the diagram. -/
theorem isEquivalence_component_of_isLimit_map (H : Homotopy f g) (c : (slice p) _⦋0⦌)
    (h : ∀ k, (H.component (p.app _ k)).IsEquivalence)
    {hq : 𝟙 K ≫ p ≫ f = q} {hr : 𝟙 K ≫ p ≫ g = r}
    (hf : slice.IsLimit q ((slice.map (𝟙 K) f hq).app _ c))
    (hg : slice.IsLimit r ((slice.map (𝟙 K) g hr).app _ c)) :
    (H.component ((slice.π p).app _ c)).IsEquivalence := by
  let a := (slice.objEquiv c).val
  let v : Δ[0] _⦋0⦌ := yonedaEquiv (𝟙 _)
  let J : Homotopy (slice.objEquiv ((slice.map (𝟙 K) f hq).app _ c)).val
      (slice.objEquiv ((slice.map (𝟙 K) g hr).app _ c)).val :=
    Homotopy.mk' (a ▷ Δ[1] ≫ H.h)
      (by rw [ι₀_comp_assoc, H.h₀, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp])
      (by rw [ι₁_comp_assoc, H.h₁, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp])
  have hj (k) : (J.component k).IsEquivalence ↔ (H.component (a.app _ k)).IsEquivalence := by
    apply Edge.isEquivalence_iff_of_edge_eq
    rw [component_edge, component_edge, mk'_h, lift_whiskerRight_assoc, const_comp]
  have hj' (k) : (J.component ((join.inr _ _).app _ k)).IsEquivalence := by
    have he : a.app _ ((join.inr _ _).app _ k) = p.app _ k :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (slice.objEquiv c).property _) k
    rw [hj, he]
    exact h k
  have he : a.app _ ((join.inl _ _).app _ v) = (slice.π p).app _ c := by
    change (join.inl _ _ ≫ a).app _ (yonedaEquiv (𝟙 _)) = _
    rw [← yonedaEquiv_comp, Category.id_comp, slice.π_app]
  rw [← he, ← hj]
  exact hf.isEquivalence_component hg J hj' v

/-- If two functors take a cocone to colimit cocones, a natural transformation
between them is invertible at the cocone point when it is invertible on the diagram. -/
theorem isEquivalence_component_of_isColimit_map (H : Homotopy f g) (c : (coslice p) _⦋0⦌)
    (h : ∀ k, (H.component (p.app _ k)).IsEquivalence)
    {hq : 𝟙 K ≫ p ≫ f = q} {hr : 𝟙 K ≫ p ≫ g = r}
    (hf : coslice.IsColimit q ((coslice.map (𝟙 K) f hq).app _ c))
    (hg : coslice.IsColimit r ((coslice.map (𝟙 K) g hr).app _ c)) :
    (H.component ((coslice.π p).app _ c)).IsEquivalence := by
  rw [coslice.isColimit_map_iff_isLimit_op _ _ hq (opFunctor.map_id K) rfl] at hf
  rw [coslice.isColimit_map_iff_isLimit_op _ _ hr (opFunctor.map_id K) rfl] at hg
  have he (x : C.op _⦋0⦌) : (H.op.component x).IsEquivalence ↔
      (H.component (C.opObjEquiv x)).IsEquivalence := by
    rw [component_op, ← Edge.isEquivalence_opEquiv_iff (H.component _)]
    exact Edge.isEquivalence_iff_of_edge_eq ((Edge.op_edge _).trans (Edge.opEquiv_edge _).symm)
  have h' (k) : (H.op.component ((opFunctor.map p).app _ k)).IsEquivalence := by
    rw [he, opFunctor_map, Equiv.apply_symm_apply]
    exact h _
  have e := (he _).1 (H.op.isEquivalence_component_of_isLimit_map _ h' hg hf)
  have hπ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (coslice.opSliceIso_inv_comp_π p) _) ((coslice.opSliceIso p).hom.app _ c)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply,
    opFunctor_map] at hπ
  rw [hπ]
  exact e

end Homotopy
end SSet
