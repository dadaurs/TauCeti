/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op
import TauCeti.AlgebraicTopology.SimplicialSet.OppositeCocone

/-!
# Limits as colimits in the opposite, and objectwise limits of functors

The limit cones over a diagram `q : K ⟶ C` are the colimit cocones under `qᵒᵖ : Kᵒᵖ ⟶ Cᵒᵖ`. This is
the converse form of `SSet.coslice.isColimit_iff_isLimit_op`, for a cone in `C` in place of a
cocone in `C`. It transfers the interchange of colimits to limits: an objectwise limit of functors
preserves the limits that the functors preserve.

## Main results

* `SSet.slice.opCocone`: the cocone in `Cᵒᵖ` opposite to a cone in `C`.
* `SSet.slice.isLimit_iff_isColimit_opCocone`: a cone is a limit cone exactly when its opposite
  cocone is a colimit cocone.
* `SSet.slice.isLimit_map_of_forall_isLimit`: if a cone over a diagram of functors has limit cones
  as values, then its cone point preserves each limit that is preserved by all functors in the
  diagram.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.2.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet.slice

variable {C D K L S : SSet.{u}}

/-- The canonical isomorphism from a simplicial set to its double opposite. -/
private noncomputable def toOpOp (K : SSet.{u}) : K ⟶ K.op.op :=
  opFunctorCompOpFunctorIso.inv.app K

/-- The canonical isomorphism from the double opposite of a simplicial set. -/
private noncomputable def ofOpOp (K : SSet.{u}) : K.op.op ⟶ K :=
  opFunctorCompOpFunctorIso.hom.app K

private lemma isIso_toOpOp (K : SSet.{u}) : IsIso (toOpOp K) := by
  unfold toOpOp
  exact NatIso.inv_app_isIso _ _

private lemma isIso_ofOpOp (K : SSet.{u}) : IsIso (ofOpOp K) := by
  unfold ofOpOp
  exact NatIso.hom_app_isIso _ _

@[reassoc]
private lemma toOpOp_ofOpOp : toOpOp K ≫ ofOpOp K = 𝟙 K :=
  opFunctorCompOpFunctorIso.inv_hom_id_app K

@[reassoc]
private lemma map_ofOpOp (f : K ⟶ L) :
    opFunctor.map (opFunctor.map f) ≫ ofOpOp L = ofOpOp K ≫ f :=
  opFunctorCompOpFunctorIso.hom.naturality f

@[reassoc]
private lemma inr_map_opIso (K : SSet.{u}) :
    join.inr K.op Δ[0] ≫ join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (join.inl Δ[0] K) := by
  rw [join.inr_map_assoc]
  refine congrArg _ ?_
  rw [Iso.comp_inv_eq, join.opFunctor_map_inl_comp_opIso_hom]

@[reassoc]
private lemma inl_map_opIso (K : SSet.{u}) :
    join.inl K.op Δ[0] ≫ join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv =
      opFunctor.map (join.inr Δ[0] K) := by
  rw [join.inl_map_assoc, Category.id_comp, Iso.comp_inv_eq,
    join.opFunctor_map_inr_comp_opIso_hom]

/-- The cocone in `Cᵒᵖ` opposite to a cone in `C`. -/
noncomputable def opCocone {q : K ⟶ C} (c : (slice q) _⦋0⦌) :
    (coslice (opFunctor.map q)) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv ≫
    opFunctor.map (objEquiv c).val, by
      have h := (objEquiv c).property
      rw [inl_map_opIso_assoc, ← Functor.map_comp, h]⟩

/-- The map underlying the cocone opposite to a cone is the opposite of the map underlying the
cone. -/
lemma objEquiv_opCocone_coe {q : K ⟶ C} (c : (slice q) _⦋0⦌) :
    (coslice.objEquiv (opCocone c)).val =
      join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv ≫
        opFunctor.map (objEquiv c).val := by
  rw [opCocone, Equiv.apply_symm_apply]

/-- The apex of the cocone in `Cᵒᵖ` opposite to a cone in `C`. -/
lemma π_app_opCocone {q : K ⟶ C} (c : (slice q) _⦋0⦌) :
    (coslice.π _).app _ (opCocone c) = opObjEquiv.symm ((π q).app _ c) := by
  rw [coslice.π_app, objEquiv_opCocone_coe, inr_map_opIso_assoc, ← Functor.map_comp,
    stdSimplex.yonedaEquiv_opIso_inv_comp_opFunctor_map, π_app]

/-- The double opposite of a join, compared with the join. -/
private lemma join_op_op (K : SSet.{u}) :
    join.map (stdSimplex.opIso ⦋0⦌).inv (toOpOp K) ≫
      (join.opIso K.op Δ[0]).inv ≫
        opFunctor.map (join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv) ≫
          ofOpOp (join Δ[0] K) = 𝟙 (join Δ[0] K) := by
  have h₃ : join.inl _ _ ≫ (join.opIso K.op Δ[0]).inv = opFunctor.map (join.inr _ _) := by
    rw [Iso.comp_inv_eq, join.opFunctor_map_inr_comp_opIso_hom]
  have h₄ : join.inr _ _ ≫ (join.opIso K.op Δ[0]).inv = opFunctor.map (join.inl _ _) := by
    rw [Iso.comp_inv_eq, join.opFunctor_map_inl_comp_opIso_hom]
  have hl : join.inl Δ[0] K ≫ join.map (stdSimplex.opIso ⦋0⦌).inv
      (toOpOp K) ≫ (join.opIso K.op Δ[0]).inv ≫
        opFunctor.map (join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv) ≫
          ofOpOp (join Δ[0] K) = join.inl Δ[0] K := by
    rw [join.inl_map_assoc, reassoc_of% h₃, ← Functor.map_comp_assoc, inr_map_opIso,
      Functor.map_comp, Category.assoc, map_ofOpOp]
    simp only [← Category.assoc]
    exact (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  have hr : join.inr Δ[0] K ≫ join.map (stdSimplex.opIso ⦋0⦌).inv
      (toOpOp K) ≫ (join.opIso K.op Δ[0]).inv ≫
        opFunctor.map (join.map (𝟙 _) (stdSimplex.opIso ⦋0⦌).inv ≫ (join.opIso Δ[0] K).inv) ≫
          ofOpOp (join Δ[0] K) = join.inr Δ[0] K := by
    rw [join.inr_map_assoc, reassoc_of% h₄, ← Functor.map_comp_assoc, inl_map_opIso, map_ofOpOp,
      toOpOp_ofOpOp_assoc]
  refine join.hom_ext_of_comp_π (join.hom_ext_stdSimplex ?_ ?_) ?_ ?_
  · rw [← Category.assoc, hl]
  · rw [← Category.assoc, hr]
  · rw [hl, Category.comp_id]
  · rw [hr, Category.comp_id]

/-- **Limits are colimits in the opposite.** A cone is a limit cone exactly when its opposite
cocone is a colimit cocone. -/
theorem isLimit_iff_isColimit_opCocone {q : K ⟶ C} (c : (slice q) _⦋0⦌) :
    IsLimit q c ↔ coslice.IsColimit (opFunctor.map q) (opCocone c) := by
  have h : toOpOp K ≫ opFunctor.map (opFunctor.map q) ≫ ofOpOp C = q := by
    rw [map_ofOpOp, toOpOp_ofOpOp_assoc]
  have := isIso_toOpOp K
  have := isIso_ofOpOp C
  rw [coslice.isColimit_iff_isLimit_op, ← isLimit_map_iff_of_isIso _ _ h]
  refine (isLimit_iff_of_val_eq ?_).symm
  have h' := join_op_op K =≫ (objEquiv c).val
  rw [Category.id_comp] at h'
  refine Eq.trans ?_ h'
  rw [objEquiv_map_app_coe, coslice.objEquiv_opSliceIso_coe, objEquiv_opCocone_coe]
  simp only [Functor.map_comp, Category.assoc, map_ofOpOp]
  rw [← join.map_comp_assoc, Category.id_comp, Category.comp_id]

/-- The image of a cone is a limit cone exactly when the image of the opposite cocone is a colimit
cocone. -/
lemma isLimit_map_iff_isColimit_opCocone {q : K ⟶ C} {r : K ⟶ D} (g : C ⟶ D) (h : 𝟙 K ≫ q ≫ g = r)
    (h' : 𝟙 K.op ≫ opFunctor.map q ≫ opFunctor.map g = opFunctor.map r) (c : (slice q) _⦋0⦌) :
    IsLimit r ((map (𝟙 K) g h).app _ c) ↔ coslice.IsColimit (opFunctor.map r)
      ((coslice.map (𝟙 K.op) (opFunctor.map g) h').app _ (opCocone c)) := by
  rw [isLimit_iff_isColimit_opCocone]
  refine coslice.isColimit_iff_of_val_eq ?_
  rw [coslice.objEquiv_map_app_coe, objEquiv_opCocone_coe, objEquiv_opCocone_coe,
    objEquiv_map_app_coe, join.map_id, join.map_id, Category.id_comp, Category.id_comp,
    Functor.map_comp, Category.assoc, Category.assoc]

/-- **An objectwise limit of functors preserves the limits that the functors preserve.** Let `D` be
a quasicategory and `c` a cone over a diagram `p : K ⟶ Fun(S, D)` whose value at every vertex of `S`
is a limit cone. If the functor `p k` sends the cone `e` in `S` to a limit cone for every vertex `k`
of `K`, then so does the cone point of `c`. -/
theorem isLimit_map_of_forall_isLimit [D.Quasicategory]
    {p : K ⟶ (ihom S).obj D} (c : (slice p) _⦋0⦌)
    (hc : ∀ x, IsLimit (p ≫ evalAt x D)
      ((map (𝟙 K) (evalAt x D) (Category.id_comp _)).app _ c)) {q : L ⟶ S} (e : (slice q) _⦋0⦌)
    (hp : ∀ k : K _⦋0⦌, IsLimit (q ≫ ihomObj₀Equiv S D (p.app _ k))
      ((map (𝟙 L) _ (Category.id_comp _)).app _ e)) {r : L ⟶ D}
    (h : 𝟙 L ≫ q ≫ ihomObj₀Equiv S D ((π p).app _ c) = r) :
    IsLimit r ((map (𝟙 L) _ h).app _ e) := by
  let p' : K.op ⟶ (ihom S.op).obj D.op := opFunctor.map p ≫ (ihomOpIso S D).hom
  let c' : (coslice p') _⦋0⦌ :=
    (coslice.map (𝟙 K.op) (ihomOpIso S D).hom (Category.id_comp _)).app _ (opCocone c)
  have hc' (x) : coslice.IsColimit (p' ≫ evalAt x D.op)
      ((coslice.map (𝟙 _) (evalAt x D.op) (Category.id_comp _)).app _ c') := by
    obtain ⟨x, rfl⟩ := S.opObjEquiv.symm.surjective x
    refine (coslice.isColimit_iff_of_val_eq ?_).1
      ((isLimit_map_iff_isColimit_opCocone _ _ (by simp) c).1 (hc x))
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
      join.map_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc,
      ihomOpIso_hom_comp_evalAt]
  have hop (x : ((ihom S).obj D) _⦋0⦌) : ihomObj₀Equiv S.op D.op
      ((ihomOpIso S D).hom.app _ (opObjEquiv.symm x)) =
        opFunctor.map (ihomObj₀Equiv S D x) := by
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv S D).symm.surjective x
    rw [ihomOpIso_hom_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hπ : ihomObj₀Equiv S.op D.op ((coslice.π p').app _ c') =
      opFunctor.map (ihomObj₀Equiv S D ((π p).app _ c)) := by
    rw [← hop]
    refine congrArg _ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_π, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    refine congrArg _ ?_
    exact π_app_opCocone c
  rw [isLimit_map_iff_isColimit_opCocone _ h (by rw [← h]; simp)]
  have := coslice.isColimit_map_of_forall_isColimit c' hc' (opCocone e) (fun k ↦ by
    obtain ⟨k, rfl⟩ := K.opObjEquiv.symm.surjective k
    refine (coslice.isColimit_iff_of_val_eq ?_).1
      ((isLimit_map_iff_isColimit_opCocone _ _ (by simp) e).1 (hp k))
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe]
    exact congrArg (fun f ↦ join.map _ _ ≫ _ ≫ f) (hop _).symm)
      (r := opFunctor.map r) (by rw [hπ, ← h]; simp)
  refine (coslice.isColimit_iff_of_val_eq ?_).1 this
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, hπ]

end SSet.slice
