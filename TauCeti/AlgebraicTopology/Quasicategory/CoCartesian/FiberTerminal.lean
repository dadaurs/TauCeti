/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
public import TauCeti.AlgebraicTopology.Quasicategory.RelativeTerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LastFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory

/-!
# Terminal objects in the fibres of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration. A terminal object of a fibre of `p` is terminal over
`S`. Hence `p` has a section whose values are terminal in the fibres, as soon as all fibres have
terminal objects. An edge of `X` between terminal objects of fibres is coCartesian if transport
along its image preserves the first of them.

## Main results

* `SSet.isLimitCone_iff_isTerminalVertex`: limits of the empty diagram are terminal vertices.
* `SSet.IsTerminalVertex.isTerminalVertexOver`: terminal objects of fibres are terminal over `S`.
* `SSet.exists_section_of_exists_isTerminalVertex`: the section of terminal objects.
* `SSet.CoCartesianTransport.isCoCartesian_of_isTerminalVertex`: edges between terminal objects.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.4.9 and 4.3.1.10.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X S J K : SSet.{u}}

/-- The limit cones of the empty diagram are the terminal vertices. -/
theorem isLimitCone_iff_isTerminalVertex (hJ : ¬ J.Nonempty) (χ : (join J Δ[0]).op ⟶ X) :
    IsLimitCone χ ↔ X.IsTerminalVertex (χ.app _ (conePoint J)) := by
  rw [isLimitCone_iff, isColimitCocone_iff_of_eq rfl, coslice.isColimit_iff_isInitialVertex_π _ hJ,
    ← isInitialVertex_op_iff]
  have h : (coslice.π _).app _ (coslice.objEquiv.symm ⟨opTranspose χ, rfl⟩) =
      yonedaEquiv (join.inr J Δ[0] ≫ opTranspose χ) := by
    rw [coslice.π_app, Equiv.apply_symm_apply]
  rw [h, yonedaEquiv_comp, opTranspose_app]

variable {p : X ⟶ S} [CoCartesianFibration p]

/-- **Terminal objects of the fibres of a coCartesian fibration are relatively terminal.** -/
theorem IsTerminalVertex.isTerminalVertexOver [S.Quasicategory] {s : S _⦋0⦌}
    {y : (fiber p s : SSet) _⦋0⦌} (hy : (fiber p s : SSet).IsTerminalVertex y) :
    IsTerminalVertexOver p y.val := by
  rw [isTerminalVertexOver_iff]
  intro n t b ht hb
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let p' := pullback.snd p b
  let r := pullback.fst p b
  have sq : IsPullback r p' p b := IsPullback.of_hasPullback _ _
  have : CoCartesianFibration p' := .of_isPullback sq
  have : (pullback p b).Quasicategory := quasicategory_of_innerFibration p'
  obtain ⟨L, -, ⟨adj⟩, -⟩ := exists_adjunction_fiber_last p'
  have hbs : b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) = s := by
    rw [← boundary.vertex_val, ← fiber.app_coe_obj₀ p y, ← ht]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb _) _).symm
  let e := fiber.isoOfIsPullbackOfEq sq hbs
  have hy' := adj.rightAdjoint_isTerminalVertex_map
    ((isTerminalVertex_iff_of_iso e.symm y).2 hy)
  rw [isTerminalVertex_iff_last_vertex] at hy'
  obtain ⟨l, hl⟩ := hy' (sq.lift t ∂Δ[n + 1].ι hb) (by
    refine yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, sq.lift_fst, ht]
      refine congrArg _ ?_
      have h : e.inv ≫ (fiber p' _).ι ≫ r = (fiber p s).ι := by
        rw [Iso.inv_comp_eq]
        exact (fiber.isoOfIsPullbackOfEq_hom_ι _ _).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) y).symm
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply, sq.lift_snd]
      refine congrArg _ ((boundary.vertex_val _ _).trans ?_)
      exact (fiber.app_coe_obj₀ p' (e.inv.app _ y)).symm)
  refine ⟨l ≫ r, by rw [← reassoc_of% hl, sq.lift_fst], ?_⟩
  have : l ≫ p' = 𝟙 _ := by
    obtain ⟨f, hf⟩ := stdSimplex.map_surjective (l ≫ p')
    have h (j) : f j = j := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hl =≫ p') (op ⦋0⦌))
        (boundary.vertex n j)
      rw [sq.lift_snd, Category.assoc, ← hf] at h
      have h' : stdSimplex.obj₀Equiv.symm j =
          (SSet.stdSimplex.map f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) := by
        rw [← boundary.vertex_val n j]
        exact h
      exact (congrArg (fun x : (Δ[n + 1] : SSet.{u}) _⦋0⦌ ↦ x 0) h').symm
    obtain rfl : f = 𝟙 _ := by
      ext j : 3
      exact h j
    rw [← hf, CategoryTheory.Functor.map_id]
  rw [Category.assoc, sq.w, reassoc_of% this]

/-- **The section of terminal objects.** If the fibres of a coCartesian fibration over the vertices
of `b : K ⟶ S` have terminal objects, then `b` lifts to a functor whose values are terminal in
the fibres, and terminal over `S`. -/
theorem exists_section_of_exists_isTerminalVertex [S.Quasicategory] (b : K ⟶ S)
    (h : ∀ k : K _⦋0⦌, ∃ x, (fiber p (b.app _ k) : SSet).IsTerminalVertex x) :
    ∃ l : K ⟶ X, l ≫ p = b ∧ ∀ k : K _⦋0⦌, IsTerminalVertexOver p (l.app _ k) := by
  obtain ⟨l, -, hl, hl'⟩ := exists_lift_of_forall_boundary_succ p (IsTerminalVertexOver p)
    (fun n t b w ht ↦ (isTerminalVertexOver_iff _ _).1 (ht _) t b rfl w)
    (initial.to K) (initial.to X) b (initial.hom_ext _ _)
    (fun y ↦ ((initial.to ((⊥ : K.Subcomplex) : SSet)).app _ y).property.elim) fun k ↦
      (h k).elim fun x hx ↦ ⟨x.val, hx.isTerminalVertexOver, fiber.app_coe_obj₀ p x⟩
  exact ⟨l, hl, hl'⟩

/-- An edge `a : x ⟶ y` over `e` is coCartesian if `y` and the transport of `x` along `e` are
terminal in their fibre. -/
theorem CoCartesianTransport.isCoCartesian_of_isTerminalVertex [S.Quasicategory] {s t : S _⦋0⦌}
    {e : Edge s t} (T : CoCartesianTransport p e) {x : (fiber p s : SSet) _⦋0⦌}
    {y : (fiber p t : SSet) _⦋0⦌} (a : Edge x.val y.val) (ha : (a.map p).edge = e.edge)
    (hx : (fiber p t : SSet).IsTerminalVertex (T.functor.app _ x))
    (hy : (fiber p t : SSet).IsTerminalVertex y) : a.IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let H : Homotopy (fiber p s).ι (T.functor ≫ (fiber p t).ι) :=
    .mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy
  have hH : (H.component x).IsCoCartesian p :=
    (T.isCoCartesian x).of_edge_eq (H.component_edge x).symm
  have hHp : p.app _ (H.component x).edge = e.edge := by
    rw [H.component_edge, Homotopy.mk'_h, ← yonedaEquiv_comp, Category.assoc, T.homotopy_comp,
      lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨g, σ, hσ⟩ := hH.exists_compStruct a (ha.trans hHp.symm)
  have hg : p.app _ g.edge = S.σ 0 t := by
    rw [← σ.d₀, δ_naturality_apply, hσ, hHp]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
      (congrArg _ e.tgt_eq)
  let g₀ : Edge (T.functor.app _ x) y :=
    Edge.mk ⟨g.edge, mem_fiber_of_app_eq_map p t g.edge (SimplexCategory.σ 0) hg⟩
      (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  obtain ⟨I⟩ := hx.nonempty_invStruct hy g₀
  exact hH.of_compStruct ((I.isEquivalence.map (fiber p t).ι).isCoCartesian p) σ

end SSet
