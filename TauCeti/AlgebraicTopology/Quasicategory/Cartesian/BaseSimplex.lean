/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Cartesian edges are detected on the `2`-simplices of the base

Let `p : X ⟶ S` be an inner fibration and `f : x ⟶ y` an edge of `X`. If the edge given by `f` in
the pullback of `X` along `τ` is Cartesian over `Δ[2]` for every `2`-simplex `τ` of `S` whose last
edge is `p f`, then `f` is `p`-Cartesian (`SSet.Edge.isCartesian_of_forall_isPullback`).

Indeed, the map `X_{/f} ⟶ X_{/y} ×_{S_{/p y}} S_{/p f}` is a right fibration, so it is a trivial
fibration as soon as its fibres are contractible. A vertex of the target has an underlying
`2`-simplex `τ` of `S`, and the fibre over it is a fibre of the corresponding map for the pullback
of `X` along `τ`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.1.3.4 and §2.4.1.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet.Edge

variable {X S : SSet.{u}} {x y : X _⦋0⦌}

/-- The fibre of a restriction map over a vertex which comes from the pullback along `τ`. -/
private lemma isWeaklyContractible_fiber {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {τ : S' ⟶ S} (sq : IsPullback t p' p τ) {σ : Δ[1] ⟶ X} {σ' : Δ[1] ⟶ X'}
    (hσ : σ' ≫ t = σ) (h : (monomorphisms SSet.{u}).rlp
      (slice.restrictionMap (stdSimplex.δ 0) p' σ'))
    (c : Δ[0] ⟶ pullback (slice.map (𝟙 _) p (by simp) :
        slice (stdSimplex.δ 0 ≫ σ) ⟶ slice (stdSimplex.δ 0 ≫ σ ≫ p))
      (slice.map (stdSimplex.δ 0) (𝟙 S) (by simp) :
        slice (σ ≫ p) ⟶ slice (stdSimplex.δ 0 ≫ σ ≫ p)))
    (g : join Δ[0] Δ[0] ⟶ X') (hg : join.inr _ _ ≫ g = stdSimplex.δ 0 ≫ σ')
    (b : join Δ[0] Δ[1] ⟶ S') (hb : join.inr _ _ ≫ b = σ' ≫ p')
    (hgb : g ≫ p' = join.map (𝟙 _) (stdSimplex.δ 0) ≫ b)
    (hg' : g ≫ t = (slice.homEquiv (c ≫ pullback.fst _ _)).val)
    (hb' : b ≫ τ = (slice.homEquiv (c ≫ pullback.snd _ _)).val) :
    IsWeaklyContractible (fiber (slice.restrictionMap (stdSimplex.δ 0) p σ) (yonedaEquiv c) :
      SSet.{u}) := by
  subst hσ
  let c' : Δ[0] ⟶ pullback (slice.map (𝟙 _) p' (by simp) :
        slice (stdSimplex.δ 0 ≫ σ') ⟶ slice (stdSimplex.δ 0 ≫ σ' ≫ p'))
      (slice.map (stdSimplex.δ 0) (𝟙 S') (by simp) :
        slice (σ' ≫ p') ⟶ slice (stdSimplex.δ 0 ≫ σ' ≫ p')) :=
    pullback.lift (slice.homEquiv.symm ⟨g, hg⟩) (slice.homEquiv.symm ⟨b, hb⟩) (slice.hom_ext (by
      rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, join.map_id, Category.id_comp, Category.comp_id, hgb]))
  have hs := slice.isPullback_restrictionMap sq (stdSimplex.δ 0 : Δ[0] ⟶ _) σ'
  have := (rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1 h).2 (yonedaEquiv c')
  refine .of_iso (fiber.isoOfIsPullbackOfEq hs (y := yonedaEquiv c') ?_)
  rw [← yonedaEquiv_comp]
  refine congrArg _ (pullback.hom_ext (slice.hom_ext ?_) (slice.hom_ext ?_))
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, slice.homEquiv_comp_map_coe,
      Equiv.apply_symm_apply, join.map_id, Category.id_comp, hg']
  · refine (congrArg (fun F ↦ (slice.homEquiv F).val) ((Category.assoc _ _ _).trans
      ((congrArg (c' ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _)))).trans ?_
    rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, hb']

/-- **Cartesian edges are detected on the `2`-simplices of the base.** An edge is Cartesian along an
inner fibration if it is so after pullback along every `2`-simplex of the base whose last edge is
the image of the edge. -/
theorem isCartesian_of_forall_isPullback {p : X ⟶ S} [InnerFibration p] (f : Edge x y)
    (h : ∀ {X' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ Δ[2]} {τ : Δ[2] ⟶ S}, IsPullback t p' p τ →
      ∀ {x' y' : X' _⦋0⦌} (f' : Edge x' y'), (f'.map t).edge = f.edge →
        (f'.map p').edge = yonedaEquiv (stdSimplex.δ 0) → f'.IsCartesian p') :
    f.IsCartesian p := by
  rw [isCartesian_iff, RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
  refine yonedaEquiv.surjective.forall.2 fun c ↦ ?_
  -- The vertex `c` consists of an edge `g` to `y` and a `2`-simplex `b` of the base.
  let c₁ : Δ[0] ⟶ _ := c ≫ pullback.fst _ _
  let c₂ : Δ[0] ⟶ _ := c ≫ pullback.snd _ _
  let g := slice.homEquiv c₁
  let b := slice.homEquiv c₂
  have hgb : g.val ≫ p = join.map (𝟙 _) (stdSimplex.δ 0) ≫ b.val := by
    have := congrArg (fun F ↦ (slice.homEquiv F).val)
      (congrArg (c ≫ ·) (pullback.condition
        (f := (slice.map (𝟙 _) p (by simp) :
          slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm f.edge) ⟶
            slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm f.edge ≫ p)))
        (g := (slice.map (stdSimplex.δ 0) (𝟙 S) (by simp) :
          slice (yonedaEquiv.symm f.edge ≫ p) ⟶
            slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm f.edge ≫ p)))))
    simp only [← Category.assoc] at this
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe, join.map_id,
      Category.id_comp] at this
    exact this.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  let e := join.coneIso.{u} 1
  let τ : Δ[2] ⟶ S := e.inv ≫ b.val
  have sq : IsPullback (pullback.fst p τ) (pullback.snd p τ) p τ := .of_hasPullback _ _
  -- The edge `f'` of the pullback given by `f`.
  let φ : Δ[1] ⟶ pullback p τ := pullback.lift (yonedaEquiv.symm f.edge) (stdSimplex.δ 0) (by
    rw [join.δ_zero_comp_coneIso_inv_assoc, b.property])
  let f' : (pullback p τ).Edge _ _ := .mk' (yonedaEquiv φ)
  have hf' : yonedaEquiv.symm f'.edge = φ := yonedaEquiv.symm_apply_apply _
  have hφ : φ ≫ pullback.fst p τ = yonedaEquiv.symm f.edge := pullback.lift_fst _ _ _
  have hc := h sq f' (by
      rw [map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, hφ, Equiv.apply_symm_apply]) (by
      rw [map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, pullback.lift_snd])
  rw [isCartesian_iff, hf'] at hc
  refine isWeaklyContractible_fiber sq hφ hc c
    (pullback.lift g.val (join.map (𝟙 _) (stdSimplex.δ 0) ≫ e.hom) ?_) (pullback.hom_ext ?_ ?_)
    e.hom ?_ ?_ (pullback.lift_fst _ _ _) (e.hom_inv_id_assoc _)
  · rw [hgb, Category.assoc, e.hom_inv_id_assoc]
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, hφ, g.property]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, join.inr_map_assoc,
      join.inr_comp_coneIso_hom]
  · rw [join.inr_comp_coneIso_hom, pullback.lift_snd]
  · exact pullback.lift_snd _ _ _

end SSet.Edge
