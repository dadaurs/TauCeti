/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardAdjunction
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushoutBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LocallyCartesian
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalTransfer
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Op
import TauCeti.CategoryTheory.Bicategory.Adjunction.OfIso

/-!
# Adjoints of the functors attached to an edge

Let `q : Y ⟶ B` be a coCartesian fibration and `e` an edge of `B` which has Cartesian lifts with any
given target. Then the Cartesian lifts assemble to a functor between the fibres, and this functor is
right adjoint to the pushforward functor of `e`. We also show that an adjunction between
quasicategories can be transported to the fibres of a second fibration, whose pushforward functors
along two edges correspond to the given adjoint functors.

## Main statements

* `SSet.HasCartesianLifts.exists_isPullbackFamily`: pullbacks of families along an edge with
  Cartesian lifts.
* `SSet.HasCartesianLifts.exists_fiberMap`: the functor given by the Cartesian lifts of an edge.
* `SSet.HasCartesianLifts.exists_fiberMap_of_op`: the dual statement for coCartesian lifts.
* `SSet.nonempty_adjunction_of_isPushforward`: transport of an adjunction.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {Y B : SSet.{u}} {q : Y ⟶ B} {e : B _⦋1⦌}

/-- An edge of `Δ[1]` is determined by its endpoints. -/
private lemma edge_ext {a b : (Δ[1] : SSet.{u}) _⦋1⦌}
    (h₁ : (Δ[1] : SSet.{u}).δ 1 a = (Δ[1] : SSet.{u}).δ 1 b)
    (h₀ : (Δ[1] : SSet.{u}).δ 0 a = (Δ[1] : SSet.{u}).δ 0 b) : a = b := by
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  · exact DFunLike.congr_fun h₁ (0 : Fin 1)
  · exact DFunLike.congr_fun h₀ (0 : Fin 1)

/-- An edge of `Δ[1]` with distinct endpoints is the nondegenerate one. -/
private lemma eq_yonedaEquiv_id {a : (Δ[1] : SSet.{u}) _⦋1⦌}
    (h : (Δ[1] : SSet.{u}).δ 1 a ≠ (Δ[1] : SSet.{u}).δ 0 a) : a = yonedaEquiv (𝟙 _) := by
  have h₀ : (a (0 : Fin 2) : Fin 2) ≤ a (1 : Fin 2) :=
    (stdSimplex.objEquiv a).toOrderHom.monotone (Fin.zero_le _)
  have h₁ : (a (0 : Fin 2) : Fin 2) ≠ a (1 : Fin 2) := fun h' ↦ h (stdSimplex.ext _ _ fun i ↦ by
    fin_cases i
    exact h')
  have h₂ := (by decide : ∀ i j : Fin 2, i ≤ j → i ≠ j → i = 0 ∧ j = 1) _ _ h₀ h₁
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  exacts [h₂.1, h₂.2]

/-- The base change to the interval along an edge with Cartesian lifts is a Cartesian fibration. -/
private lemma HasCartesianLifts.cartesianFibration_snd [InnerFibration q]
    (h : HasCartesianLifts q e) : CartesianFibration (pullback.snd q (yonedaEquiv.symm e)) := by
  let φ := yonedaEquiv.symm e
  have sq := IsPullback.of_hasPullback q φ
  have : InnerFibration (pullback.snd q φ) := .of_isPullback sq
  refine { exists_isCartesian_lift := fun {y s} d ↦ ?_ }
  have := quasicategory_of_innerFibration (pullback.snd q φ)
  by_cases hs : s = (pullback.snd q φ).app _ y
  · subst hs
    refine ⟨y, Edge.id y, (Edge.isEquivalence_id y).isCartesian _, edge_ext ?_ ?_⟩
    · rw [Edge.src_eq, d.src_eq]
    · rw [Edge.tgt_eq, d.tgt_eq]
  · have hd : d.edge = yonedaEquiv (𝟙 _) := eq_yonedaEquiv_id (by rwa [d.src_eq, d.tgt_eq])
    have hφ : φ.app _ d.edge = e := by
      rw [hd, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    have hy : q.app _ ((pullback.fst q φ).app _ y) = B.δ 0 e := by
      rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply, ← d.tgt_eq,
        δ_naturality_apply, hφ]
    obtain ⟨x, g, hg, hge⟩ := hasCartesianLifts_iff.1 h _ hy
    -- The pair of `g` and the nondegenerate edge of the interval.
    let l : Δ[1] ⟶ pullback q φ := pullback.lift (yonedaEquiv.symm g.edge) (yonedaEquiv.symm d.edge)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hge, hφ])
    have h₁ : (pullback.fst q φ).app _ (yonedaEquiv l) = g.edge := by
      rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have h₂ : (pullback.snd q φ).app _ (yonedaEquiv l) = d.edge := by
      rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have ht : (pullback q φ : SSet).δ 0 (yonedaEquiv l) = y := by
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, h₁, g.tgt_eq]
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, h₂, d.tgt_eq]
    let k : Edge _ y := Edge.mk (yonedaEquiv l) rfl ht
    exact ⟨_, k, .of_isPullback sq (hg.of_edge_eq h₁.symm), h₂⟩

/-- **Pullback of families along an edge with Cartesian lifts.** -/
theorem HasCartesianLifts.exists_isPullbackFamily [Quasicategory B] [CoCartesianFibration q]
    (h : HasCartesianLifts q e) {A : SSet.{u}} (v : A ⟶ Y) (hv : v ≫ q = const (B.δ 0 e)) :
    ∃ u : A ⟶ Y, IsPullbackFamily q e u v := by
  let φ := yonedaEquiv.symm e
  have sq := IsPullback.of_hasPullback q φ
  have := h.cartesianFibration_snd
  let j : A ⟶ pullback q φ :=
    sq.lift v (const (stdSimplex.obj₀Equiv.symm 1)) (by
      rw [hv, const_comp]
      exact congrArg const (Edge.mk' e).yonedaEquiv_symm_edge_app_one.symm)
  obtain ⟨w, H, hH, hc⟩ := CartesianFibration.exists_isPullbackFamily (pullback.snd q φ)
    (Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) j (by
      rw [sq.lift_snd]
      exact congrArg const (by decide))
  rw [Edge.mk'_edge, Equiv.symm_apply_apply, Category.comp_id] at hH
  refine ⟨w ≫ pullback.fst q φ, ?_⟩
  rw [← show j ≫ pullback.fst q φ = v from sq.lift_fst _ _ _]
  refine ⟨H.postcomp (pullback.fst q φ), ?_, fun a ↦ ?_⟩
  · rw [Homotopy.postcomp_h, Category.assoc, pullback.condition, reassoc_of% hH]
  · rw [Homotopy.component_postcomp]
    exact (Edge.isCartesian_map_iff_of_isPullback sq _).2 (hc a)

/-- **The functor given by Cartesian lifts.** If the edge `e` has Cartesian lifts with any given
target, then these are the components of a pullback functor between the fibres. -/
theorem HasCartesianLifts.exists_fiberMap [Quasicategory B] [CoCartesianFibration q]
    {x z : B _⦋0⦌} {e : B.Edge x z} (h : HasCartesianLifts q e.edge) :
    ∃ R : (fiber q z : SSet) ⟶ (fiber q x : SSet),
      IsPullbackFamily q e.edge (R ≫ (fiber q x).ι) (fiber q z).ι := by
  obtain ⟨u, H, hH, hc⟩ := h.exists_isPullbackFamily (fiber q z).ι
    ((fiber.ι_comp q z).trans (congrArg const e.tgt_eq.symm))
  refine ⟨fiber.lift u q _ ?_, ?_⟩
  · rw [← H.h₀, Category.assoc, hH]
    exact Edge.ι₀_snd_yonedaEquiv_symm_edge e
  · rw [fiber.lift_ι]
    exact ⟨H, hH, hc⟩

/-- A pullback of families for the opposite map is a pushforward. -/
theorem IsPullbackFamily.of_op {A : SSet.{u}} {u v : A ⟶ Y}
    (h : IsPullbackFamily (opFunctor.map q) (opObjEquiv.symm e) (opFunctor.map v)
      (opFunctor.map u)) : IsPushforward q e u v := by
  obtain ⟨H, hH, hc⟩ := h
  obtain ⟨H, rfl⟩ := Homotopy.op_surjective H
  refine ⟨H, opFunctor.map_injective ?_, fun a ↦ ?_⟩
  · refine (cancel_epi (A.op ◁ (stdSimplex.opIso ⦋1⦌).inv)).1 ?_
    rw [Homotopy.op_h] at hH
    refine ((congrArg (_ ≫ ·) (opFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm).trans
      (hH.trans ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (opFunctor.map_comp _ _)).symm
    exact ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
      (stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm _))).symm
  · refine (Edge.isCoCartesian_iff_isCartesian_opEquiv _ _).2 ((hc (A.opObjEquiv.symm a)).of_edge_eq
      ?_)
    rw [Homotopy.component_op]
    exact (Edge.op_edge _).trans (Edge.opEquiv_edge _).symm

/-- **The functor given by coCartesian lifts.** For a Cartesian fibration, if the edge `e` has
coCartesian lifts with any given source, then these are the components of a pushforward functor
between the fibres. -/
theorem HasCartesianLifts.exists_fiberMap_of_op [Quasicategory B] [CartesianFibration q]
    {x z : B _⦋0⦌} {e : B.Edge x z}
    (h : HasCartesianLifts (opFunctor.map q) (opObjEquiv.symm e.edge)) :
    ∃ L : (fiber q x : SSet) ⟶ (fiber q z : SSet),
      IsPushforward q e.edge (fiber q x).ι (L ≫ (fiber q z).ι) := by
  obtain ⟨u, hu⟩ := h.exists_isPullbackFamily (opFunctor.map (fiber q x).ι) (by
    rw [← opFunctor.map_comp, fiber.ι_comp, op_δ, Equiv.apply_symm_apply]
    exact congrArg (fun b ↦ opFunctor.map (const b)) e.src_eq.symm)
  obtain ⟨u, rfl⟩ := opFunctor.map_surjective u
  obtain ⟨H, hH, hc⟩ := hu.of_op
  refine ⟨fiber.lift u q _ ?_, ?_⟩
  · rw [← H.h₁, Category.assoc, hH]
    exact Edge.ι₁_snd_yonedaEquiv_symm_edge e
  · rw [fiber.lift_ι]
    exact ⟨H, hH, hc⟩

/-- **Transport of an adjunction.** Let `L` and `R` be adjoint functors between quasicategories `X`
and `Z`, which are equivalent to the fibres of `q` over `x` and `z`. Suppose that these equivalences
turn `L` into pushforward along an edge `e : x ⟶ z` and `R` into pushforward along an edge
`d : z ⟶ x`. Then the pushforward functor of `e` is left adjoint to that of `d`. -/
theorem nonempty_adjunction_of_isPushforward [InnerFibration q] {x z : B _⦋0⦌} {e : B.Edge x z}
    {d : B.Edge z x} {X Z : QCat.{u}} {L : X ⟶ Z} {R : Z ⟶ X} (adj : Bicategory.Adjunction L R)
    {a : X ⟶ ⟨fiber q x, inferInstance⟩} (ha : QCat.IsCategoricalEquivalence a)
    {b : Z ⟶ ⟨fiber q z, inferInstance⟩} (hb : QCat.IsCategoricalEquivalence b)
    (hL : IsPushforward q e.edge (a.hom ≫ (fiber q x).ι) (L.hom ≫ b.hom ≫ (fiber q z).ι))
    (hR : IsPushforward q d.edge (b.hom ≫ (fiber q z).ι) (R.hom ≫ a.hom ≫ (fiber q x).ι))
    {L' : (⟨fiber q x, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q z, inferInstance⟩}
    {R' : (⟨fiber q z, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q x, inferInstance⟩}
    (hL' : IsPushforward q e.edge (fiber q x).ι (L'.hom ≫ (fiber q z).ι))
    (hR' : IsPushforward q d.edge (fiber q z).ι (R'.hom ≫ (fiber q x).ι)) :
    Nonempty (Bicategory.Adjunction L' R') := by
  obtain ⟨a, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 ha
  obtain ⟨b, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 hb
  obtain ⟨_, hα⟩ := IsPushforward.exists_isEquivalence (v := (L ≫ b.hom).hom)
    (w := (a.hom ≫ L').hom) hL (hL'.precomp a.hom.hom) e.tgt_eq
  obtain ⟨_, hβ⟩ := IsPushforward.exists_isEquivalence (v := (R ≫ a.hom).hom)
    (w := (b.hom ≫ R').hom) hR (hR'.precomp b.hom.hom) d.tgt_eq
  obtain ⟨i⟩ := QCat.nonempty_iso_of_isEquivalence (f := L ≫ b.hom) (g := a.hom ≫ L') hα
  obtain ⟨j⟩ := QCat.nonempty_iso_of_isEquivalence (f := R ≫ a.hom) (g := b.hom ≫ R') hβ
  exact ⟨TauCeti.adjunctionOfEquivalence a b adj i j⟩

end SSet
