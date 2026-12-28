/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Unfurling
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Cellular
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# The twisted arrows of a simplicial set localize to it

The projection `Tw(K) ⟶ K` of the twisted arrows of a simplicial set to their sources is a
localization at the vertical edges, which are the edges that change the target only. On a simplex
the projection from the poset of intervals has the section `i ↦ [i, n]`, and the vertical edges
`[i, n] ⟶ [i, j]` compare the composite with the identity. The general case follows, because both
sides preserve colimits.

## Main results

* `SSet.corr.verticalEdges K`: the vertical edges of the twisted arrows of `K`.
* `SSet.corr.isLocalization_twistedArrowFst`: the projection to the source is the localization at
  the vertical edges.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet.corr

variable {K L X S : SSet.{u}} {n : SimplexCategory}

/-- The vertical edges of the twisted arrows of `K`: the images of the edges `[i, l] ⟶ [i, j]` of
the interval posets of the simplices of `K`. -/
@[expose]
def verticalEdges (K : SSet.{u}) : Set ((twistedArrow.obj K) _⦋1⦌) :=
  {w | ∃ (n : SimplexCategory) (y : K.obj (op n)) (i j l : Fin (n.len + 1)) (h : i ≤ j)
    (e : j ≤ l), (diagram (𝟙 _) y).app _ (verticalEdge h e) = w}

lemma diagram_app (g : twistedArrow.obj K ⟶ X) (y : K.obj (op n)) {m : SimplexCategoryᵒᵖ}
    (x : (shape.obj n).obj m) :
    (diagram g y).app m x = g.app m ((diagram (𝟙 _) y).app m x) := by
  conv_lhs => rw [← Category.id_comp g, diagram_comp]
  rfl

lemma diagram_mem_verticalEdges (y : K.obj (op n)) {i j l : Fin (n.len + 1)} (h : i ≤ j)
    (e : j ≤ l) : (diagram (𝟙 _) y).app _ (verticalEdge h e) ∈ verticalEdges K :=
  ⟨n, y, i, j, l, h, e, rfl⟩

lemma map_mem_verticalEdges (f : K ⟶ L) {w : (twistedArrow.obj K) _⦋1⦌}
    (hw : w ∈ verticalEdges K) : (twistedArrow.map f).app _ w ∈ verticalEdges L := by
  obtain ⟨n, y, i, j, l, h, e, rfl⟩ := hw
  rw [← diagram_app, ← Category.comp_id (twistedArrow.map f), diagram_map_comp]
  exact diagram_mem_verticalEdges _ h e

/-- The interval diagrams of a map out of twisted arrows have Cartesian vertical edges exactly when
the map sends the vertical edges to Cartesian edges. -/
lemma forall_hasCartesianVerticalEdges_iff (p : X ⟶ S) (g : twistedArrow.obj K ⟶ X) :
    (∀ (n : SimplexCategory) (y : K.obj (op n)), HasCartesianVerticalEdges p (diagram g y)) ↔
      ∀ w ∈ verticalEdges K, ((Edge.mk' w).map g).IsCartesian p := by
  refine ⟨?_, fun H n y i j l h e ↦ ?_⟩
  · rintro H _ ⟨n, y, i, j, l, h, e, rfl⟩
    exact (H n y h e).of_edge_eq (by rw [Edge.mk'_edge, diagram_app]; rfl)
  · exact (H _ (diagram_mem_verticalEdges y h e)).of_edge_eq (by
      rw [Edge.mk'_edge, diagram_app]; rfl)

@[reassoc]
lemma twistedArrowFst_naturality (f : K ⟶ L) :
    twistedArrow.map f ≫ twistedArrowFst L = twistedArrowFst K ≫ f :=
  (ordinalSubdivision.projection inclusion).naturality f

lemma diagram_twistedArrowFst (y : K.obj (op n)) :
    diagram (twistedArrowFst K) y = lower n ≫ yonedaEquiv.symm y := by
  ext m x
  obtain ⟨f, rfl⟩ := Double.chainEquiv.surjective x
  refine (diagram_chain _ y f).trans (Eq.trans ?_ (yonedaEquiv_symm_app y _).symm)
  exact (congrArg (fun a ↦ a y) (K.map_comp f.op (inclusion.app m.unop).op)).symm

lemma lower_verticalEdge {i j l : Fin (n.len + 1)} (h : i ≤ j) (e : j ≤ l) :
    (lower.{u} n).app _ (verticalEdge h e) =
      (Δ[n.len] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i) := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  fin_cases k <;> rfl

/-- The projection to the source sends vertical edges to degenerate edges. -/
lemma twistedArrowFst_app_verticalEdges {w : (twistedArrow.obj K) _⦋1⦌} (hw : w ∈ verticalEdges K) :
    ∃ x : K _⦋0⦌, (twistedArrowFst K).app _ w = K.σ 0 x := by
  obtain ⟨n, y, i, j, l, h, e, rfl⟩ := hw
  refine ⟨(yonedaEquiv.symm y).app _ (stdSimplex.obj₀Equiv.symm i), ?_⟩
  rw [← diagram_app, diagram_twistedArrowFst, NatTrans.comp_app_apply, lower_verticalEdge]
  exact (yonedaEquiv.symm y).naturality_apply _ _

/-- The section `i ↦ [i, n]` of the projection from the intervals to their lower endpoints. -/
private def lowerSection (n : SimplexCategory) : stdSimplex.obj n ⟶ shape.{u}.obj n where
  app _ := ↾fun x ↦ (show Monotone (fun i ↦ interval (n := n) (x.down.toOrderHom i)
    (Fin.last n.len) (Fin.le_last _)) from
    fun _ _ e ↦ ⟨x.down.toOrderHom.monotone e, le_rfl⟩).functor
  naturality _ _ _ := rfl

private lemma lowerSection_lower (n : SimplexCategory) :
    lowerSection.{u} n ≫ lower n = 𝟙 _ := by
  ext m x
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

/-- The section of the projection from intervals becomes an inverse after inverting the vertical
edges. -/
private lemma nonempty_iso_lower_comp (n : SimplexCategory) {E : SSet.{u}} [Quasicategory E]
    (g : shape.{u}.obj n ⟶ E)
    (hg : ∀ (i j l : Fin (n.len + 1)) (h : i ≤ j) (e : j ≤ l),
      (Edge.mk' (g.app _ (verticalEdge h e))).IsEquivalence) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (lower n ≫ lowerSection n ≫ g)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g)) := by
  let J : Index.{u} n ⥤ Index.{u} n := Monotone.functor
    (f := fun x ↦ interval (OrderDual.ofDual x.down).fst (Fin.last _) (Fin.le_last _))
    fun _ _ h ↦ ⟨h.1, le_rfl⟩
  let ε : J ⟶ 𝟭 _ := { app x := homOfLE ⟨le_rfl, Fin.le_last _⟩ }
  have := HomotopyCategory.nonempty_iso_mk_nerveMap_comp (L := g) (.rel J (𝟭 _) ⟨ε, fun x ↦ ?_⟩)
  · exact this
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (hg _ _ _ (OrderDual.ofDual x.down).fst_le_snd (Fin.le_last _))
    refine congrArg (g.app (op ⦋1⦌)) (CategoryTheory.Functor.ext (fun k ↦ ?_)
      fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases k <;> rfl

instance : PreservesColimitsOfSize.{u, u} twistedArrow.{u} := by
  unfold twistedArrow
  infer_instance

instance : twistedArrow.{u}.PreservesMonomorphisms := by
  unfold twistedArrow
  infer_instance

private lemma isIso_homMk_map_twistedArrowFst {w : (twistedArrow.obj K) _⦋1⦌}
    (hw : w ∈ verticalEdges K) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (twistedArrowFst K))) := by
  obtain ⟨x, hx⟩ := twistedArrowFst_app_verticalEdges hw
  refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (e := Edge.id x)
    (e' := (Edge.mk' w).map (twistedArrowFst K)) hx.symm).1 ?_
  rw [HomotopyCategory.homMk_id]
  infer_instance

private lemma isLocalization_twistedArrowFst_stdSimplex (n : ℕ) :
    IsLocalization (twistedArrowFst (Δ[n] : SSet.{u})) (verticalEdges Δ[n]) := by
  let e : twistedArrow.obj (Δ[n] : SSet.{u}) ≅ shape.obj ⦋n⦌ := twistedArrowIso.app ⦋n⦌
  let y : (Δ[n] : SSet.{u}) _⦋n⦌ := yonedaEquiv (𝟙 _)
  have hy {Z : SSet.{u}} (g : twistedArrow.obj Δ[n] ⟶ Z) : e.inv ≫ g = diagram g y := by
    rw [diagram, Equiv.symm_apply_apply]
    exact congrArg (e.inv ≫ ·) ((congrArg (· ≫ g) (twistedArrow.map_id Δ[n])).trans
      (Category.id_comp g)).symm
  have he : e.inv ≫ twistedArrowFst Δ[n] = lower ⦋n⦌ := by
    rw [hy, diagram_twistedArrowFst, Equiv.symm_apply_apply]
    exact Category.comp_id _
  have he' : twistedArrowFst Δ[n] = e.hom ≫ lower ⦋n⦌ := (Iso.inv_comp_eq e).1 he
  refine .of_section (lowerSection ⦋n⦌ ≫ e.inv) ?_ (fun _ ↦ isIso_homMk_map_twistedArrowFst)
    fun E _ g hg ↦ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans (lowerSection_lower _))
  · obtain ⟨i⟩ := nonempty_iso_lower_comp ⦋n⦌ (e.inv ≫ g) fun i j l h h' ↦ by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hg _ (diagram_mem_verticalEdges y h h'))
      rw [hy]
      exact (diagram_app g y _).symm
    have j := (mapHomotopyCategory ((pre e.hom).app E)).mapIso i
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
      pre_app_app_ihomObj₀Equiv_symm, e.hom_inv_id_assoc] at j
    refine ⟨eqToIso ?_ ≪≫ j⟩
    rw [he', Category.assoc, Category.assoc]

/-- **The twisted arrows of `K` localize to `K`** at the vertical edges. -/
theorem isLocalization_twistedArrowFst (K : SSet.{u}) :
    IsLocalization (twistedArrowFst K) (verticalEdges K) :=
  IsLocalization.app_of_stdSimplex (φ := ordinalSubdivision.projection inclusion)
    (F := twistedArrow) (G := 𝟭 _) (W := verticalEdges) (fun f _ hw ↦ map_mem_verticalEdges f hw)
    (fun _ _ ↦ isIso_homMk_map_twistedArrowFst) isLocalization_twistedArrowFst_stdSimplex K

end SSet.corr
