/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableDuality
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.AssociatedAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PreservingMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.SubcategorySimplices

/-!
# Equivalences in the category of presentable quasicategories

Let `κ` be an uncountable regular cardinal. The functors of several variables between presentable
quasicategories that preserve small colimits in each variable and `κ`-compact objects form a
subcategory of the `∞`-category of all functors of several variables that preserve small colimits in
each variable. An equivalence of presentable quasicategories preserves `κ`-compact objects. We
deduce that the inclusion of the subcategory reflects equivalences and that two functors to the
subcategory are equivalent if their composites with the inclusion are.

## Main results

* `SSet.PresentableTensor.isEquivalence_of_map_ι`
* `SSet.PresentableTensor.equivalentFunctors_of_comp_ι`

## References

* J. Lurie, *Higher Topos Theory*, §5.5.7.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet.PresentableTensor

open QCat MultilinearOperators HomotopyCategory

variable {κ : Cardinal.{w}}

/-- Edges in the image of the inclusion are given by functors that preserve compact objects. -/
private lemma exists_preserving_edge (d : PresentableTensor.{w, u} κ _⦋1⦌) :
    ∃ (X Y : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)) (f : X ⟶ Y),
      (compactRestriction.{w, u} κ).preserving f ∧ (edgeMk f).edge = (ι κ).app _ d := by
  obtain ⟨X, hX⟩ := (vertexEquiv _).symm.surjective ((PresentableTensor.{w, u} κ).δ 1 d)
  obtain ⟨Y, hY⟩ := (vertexEquiv _).symm.surjective ((PresentableTensor.{w, u} κ).δ 0 d)
  obtain ⟨f, hf⟩ := edgeMk_surjective (Edge.mk d hX.symm hY.symm)
  refine ⟨_, _, f.hom, f.property, ?_⟩
  refine .trans ?_ (congrArg (fun e ↦ (ι κ).app (op ⦋1⦌) (Edge.edge e)) hf)
  refine .trans ?_ (Edge.map_edge _ _)
  refine ((congrArg Edge.edge (edgeMk_map_simplicialNerveMap (WideSubcategory.simplicialInclusion
    (compactRestriction.{w, u} κ).preserving) f)).trans ((Edge.ofEq_edge _ _ _).trans ?_)).symm
  exact congrArg (fun k ↦ (edgeMk k).edge)
    ((Equiv.symm_apply_eq _).2 (WideSubcategory.eHomEquiv_ι f))

/-- Composites of a functor preserving compact objects with an equivalence preserve compact
objects. -/
private lemma exists_preserving_of_comp
    {x y z : (SimplicialNerve (MultilinearOperators smallShape.{w, u} (objects.{w, u} κ))) _⦋0⦌}
    {d₁ : Edge x y} {d₂ : Edge y z} {d₃ : Edge x z} (h : homMk d₁ ≫ homMk d₂ = homMk d₃)
    (h₂ : d₂.IsEquivalence)
    {X Y : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)} {f : X ⟶ Y}
    (hf : (compactRestriction.{w, u} κ).preserving f) (h₁ : (edgeMk f).edge = d₁.edge) :
    ∃ (X Y : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)) (f : X ⟶ Y),
      (compactRestriction.{w, u} κ).preserving f ∧ (edgeMk f).edge = d₃.edge := by
  obtain rfl : (vertexEquiv _).symm X = x := by rw [← (edgeMk f).src_eq, h₁, d₁.src_eq]
  obtain rfl : (vertexEquiv _).symm Y = y := by rw [← (edgeMk f).tgt_eq, h₁, d₁.tgt_eq]
  obtain rfl := Edge.ext h₁
  exact exists_preserving_of_homMk_comp_eq (Edge.isEquivalence_id _) h₂ hf
    (by rw [homMk_id, Category.id_comp, h])

/-- An isomorphism of finite pointed sets is inert. -/
private lemma inert_of_isEquivalence {x y : (nerve FinPointed.{u}) _⦋0⦌} {e : Edge x y}
    (he : e.IsEquivalence) : FinPointed.inert e.edge.hom := by
  have : IsIso e.edge.hom := (nerve.isEquivalence_mk'_iff _).1
    ((Edge.isEquivalence_iff_of_edge_eq (Edge.mk'_edge _).symm).1 he)
  refine ((FinPointed.inert_iff _).trans (FinPointed.Hom.isInert_iff _)).2 fun j _ ↦
    ⟨(inv e.edge.hom).toFun j, ?_, fun i hi ↦ ?_⟩
  · exact congrArg (fun f ↦ FinPointed.Hom.toFun f j) (IsIso.inv_hom_id e.edge.hom)
  · subst hi
    exact (congrArg (fun f ↦ FinPointed.Hom.toFun f i) (IsIso.hom_inv_id e.edge.hom)).symm

/-- **The inclusion reflects equivalences.** -/
theorem isEquivalence_of_map_ι {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {x y : PresentableTensor.{w, w + 1} κ _⦋0⦌} {e : Edge x y} (he : (e.map (ι κ)).IsEquivalence) :
    e.IsEquivalence := by
  let q := projection
    (MultilinearOperators.toFinPointed smallShape.{w, w + 1} (objects.{w, w + 1} κ))
  have h₀ : (e.map (proj κ)).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq ((Edge.map_edge _ _).trans (Edge.map_edge _ _).symm)).1
      (he.map q)
  have h₁ : FinPointed.inert (e.map (proj κ)).edge.hom := inert_of_isEquivalence h₀
  have h₂ := isCoCartesian_map_toRexTensor e h₁ (he.isCoCartesian q)
  refine ((isCategoricalEquivalence_toRexTensor hκ hκ').isEquivalence_map_iff e).1
    ((Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ (RexTensor.proj κ)).2
      ⟨h₂, (Edge.isEquivalence_iff_of_edge_eq ?_).1 h₀⟩)
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← toRexTensor_proj]
  rfl

/-- **The inclusion is a monomorphism of `∞`-categories.** Two functors to the subcategory are
equivalent if their composites with the inclusion are. -/
theorem equivalentFunctors_of_comp_ι {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {K : SSet.{w + 2}} {D D' : K ⟶ PresentableTensor.{w, w + 1} κ}
    (h : EquivalentFunctors (D ≫ ι κ) (D' ≫ ι κ)) : EquivalentFunctors D D' := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  have : Mono (ι.{w, w + 1} κ) :=
    mono_simplicialNerveMap_of_mono _ fun _ _ h ↦ WideSubcategory.ext h
  obtain ⟨W, hW⟩ := exists_comp_simplicialNerveMap_simplicialInclusion_eq
    (W := (compactRestriction.{w, w + 1} κ).preserving) (fun _ _ _ _ ↦ preserving_of_edge) H.h
      fun ⟨e, t⟩ ↦ by
    let v : Edge (yonedaEquiv (stdSimplex.δ 1) : (Δ[1] : SSet.{w + 2}) _⦋0⦌)
        (yonedaEquiv (stdSimplex.δ 0)) := Edge.mk (yonedaEquiv (𝟙 _))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
    by_cases ht₀ : t 1 = 0
    · obtain ⟨X, Y, f, hf, h⟩ := exists_preserving_edge (D.app _ e)
      refine ⟨X, Y, f, hf, h.trans ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋1⦌)) e).symm.trans ?_
      refine congrArg (H.h.app _) (Prod.ext (ι₀_app_fst _) (stdSimplex.ext _ _ fun i ↦ ?_))
      refine (ι₀_app_snd_apply _ _).trans ?_
      exact (le_antisymm (((stdSimplex.asOrderHom t).monotone (Fin.le_last i)).trans ht₀.le)
        (Fin.zero_le _)).symm
    by_cases ht₁ : t 0 = 1
    · obtain ⟨X, Y, f, hf, h⟩ := exists_preserving_edge (D'.app _ e)
      refine ⟨X, Y, f, hf, h.trans ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋1⦌)) e).symm.trans ?_
      refine congrArg (H.h.app _) (Prod.ext (ι₁_app_fst _) (stdSimplex.ext _ _ fun i ↦ ?_))
      refine (ι₁_app_snd_apply _ _).trans ?_
      exact (le_antisymm (Fin.le_last _)
        (ht₁.ge.trans ((stdSimplex.asOrderHom t).monotone (Fin.zero_le i)))).symm
    obtain rfl : t = v.edge := stdSimplex.ext _ _ fun i ↦ by
      fin_cases i
      · exact by_contra fun h ↦ ht₁ (Fin.eq_one_of_ne_zero _ h)
      · exact Fin.eq_one_of_ne_zero _ ht₀
    obtain ⟨X, Y, f, hf, h⟩ := exists_preserving_edge (D.app _ e)
    refine exists_preserving_of_comp (homMk_comp_homMk
      (((Edge.CompStruct.compId (Edge.mk' e)).tensor (.idComp v)).map H.h)) ?_ hf (h.trans ?_)
    · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH ((SimplicialObject.δ K 0) e))
      rw [Homotopy.component_edge, yonedaEquiv_comp, Edge.map_edge, Edge.tensor_edge, Edge.id_edge,
        σ_zero_eq_yonedaEquiv_const]
      rfl
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋1⦌)) e).symm.trans ?_
      rw [Edge.map_edge, Edge.tensor_edge]
      refine congrArg (H.h.app _) (Prod.ext (ι₀_app_fst _) (stdSimplex.ext _ _ fun i ↦ ?_))
      refine (ι₀_app_snd_apply _ _).trans ?_
      fin_cases i <;> rfl
  let G : Homotopy D D' := .mk' W ((cancel_mono (ι κ)).1 (by rw [Category.assoc, hW, H.h₀]))
    ((cancel_mono (ι κ)).1 (by rw [Category.assoc, hW, H.h₁]))
  refine .of_homotopy G fun x ↦ isEquivalence_of_map_ι hκ hκ' ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH x)
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    Category.assoc, Homotopy.mk'_h, hW]

end SSet.PresentableTensor

end
