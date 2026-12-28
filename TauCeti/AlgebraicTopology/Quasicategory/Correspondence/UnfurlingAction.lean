/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingFiber
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedArrowLocalization
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# The functors of fibres of an unfurling

Let `p : X ⟶ S` be a map which can be unfurled along `g : Tw(T) ⟶ S`. The image under `g` of an
edge `t : s₀ ⟶ s₁` of `T` is a span `c₀ ⟵ c ⟶ c₁` in `S`. The fibres of the unfurling over `s₀` and
`s₁` are the fibres of `p` over `c₀` and `c₁`, and the functor associated to `t` is pullback along
the first leg of the span followed by pushforward along the second.

## Main results

* `SSet.unfurling.isPushforward`: the pushforward along `t` of a family of objects of the fibre over
  `c₀` is computed by its pullback to `c` and the pushforward of the pullback to `c₁`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

open corr

variable {X S T A : SSet.{u}} {p : X ⟶ S} {g : twistedArrow.obj T ⟶ S}

/-- Families of spans are given by two homotopies with the same start. -/
private lemma exists_span {v u₀ u₁ : A ⟶ X} (H₀ : Homotopy v u₀) (H₁ : Homotopy v u₁) :
    ∃ G : A ⊗ shape.obj ⦋1⦌ ⟶ X, A ◁ left ≫ G = H₀.h ∧ A ◁ right ≫ G = H₁.h := by
  obtain ⟨s, hl, hr⟩ := corr.exists_diagram (l := MonoidalClosed.curry H₀.h)
    (r := MonoidalClosed.curry H₁.h) (by
      rw [← curry_natural_left, ← curry_natural_left]
      congr 1
      rw [whiskerLeft_stdSimplex_δ_one, Category.assoc, Category.assoc, H₀.h₀, H₁.h₀])
  refine ⟨MonoidalClosed.uncurry s, ?_, ?_⟩
  · rw [← uncurry_natural_left, hl, uncurry_curry]
  · rw [← uncurry_natural_left, hr, uncurry_curry]

private lemma span_hom_ext {G G' : A ⊗ shape.obj ⦋1⦌ ⟶ X} (hl : A ◁ left ≫ G = A ◁ left ≫ G')
    (hr : A ◁ right ≫ G = A ◁ right ≫ G') : G = G' := by
  apply (MonoidalClosed.curry_injective)
  refine leg_ext ?_ ?_
  · rw [← curry_natural_left, ← curry_natural_left, hl]
  · rw [← curry_natural_left, ← curry_natural_left, hr]

/-- The twisted arrows of a cylinder project to the product with the interval poset. -/
private noncomputable def cylinderShape (A : SSet.{u}) :
    twistedArrow.obj (A ⊗ Δ[1]) ⟶ A ⊗ shape.obj ⦋1⦌ :=
  CartesianMonoidalCategory.lift (twistedArrow.map (fst _ _) ≫ twistedArrowFst _)
    (twistedArrow.map (snd _ _) ≫ (twistedArrowIso.app ⦋1⦌).hom)

private lemma diagram_twistedArrowIso {m n : SimplexCategory} (θ : m ⟶ n) :
    diagram (X := stdSimplex.{u}.obj n) (twistedArrowIso.app n).hom (stdSimplex.objEquiv.symm θ) =
      shape.map θ := by
  have h : yonedaEquiv.symm (stdSimplex.objEquiv.symm θ) = stdSimplex.{u}.map θ :=
    yonedaEquiv.symm_apply_apply (stdSimplex.{u}.map θ)
  refine (congrArg (fun k ↦ twistedArrowIso.inv.app m ≫ twistedArrow.map k ≫
    (twistedArrowIso.app n).hom) h).trans ?_
  exact (Iso.inv_comp_eq (twistedArrowIso.app m)).2 (twistedArrowIso.hom.naturality θ)

private lemma shape_map_const (n : SimplexCategory) (i : Fin 2) :
    shape.{u}.map (n.const ⦋1⦌ i) = const (ComposableArrows.mk₀ (interval i i le_rfl)) := by
  ext m x
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

private lemma const_one_left : const (stdSimplex.obj₀Equiv.symm 1) ≫ left.{u} =
    (const (ComposableArrows.mk₀ (interval 0 0 le_rfl)) : A ⟶ _) := by
  rw [const_comp]
  exact congrArg const (ComposableArrows.ext₀ rfl)

private lemma const_one_right : const (stdSimplex.obj₀Equiv.symm 1) ≫ right.{u} =
    (const (ComposableArrows.mk₀ (interval 1 1 le_rfl)) : A ⟶ _) := by
  rw [const_comp]
  exact congrArg const (ComposableArrows.ext₀ rfl)

private lemma diagram_cylinderShape_comp (G : A ⊗ shape.obj ⦋1⦌ ⟶ X) {n : SimplexCategory}
    (a : A.obj (op n)) (θ : n ⟶ ⦋1⦌) :
    diagram (cylinderShape A ≫ G) (a, stdSimplex.objEquiv.symm θ) =
      CartesianMonoidalCategory.lift (lower n ≫ yonedaEquiv.symm a) (shape.map θ) ≫ G := by
  rw [diagram_comp]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, ← diagram_comp, cylinderShape, lift_fst, diagram_map_comp,
      diagram_twistedArrowFst]
    rfl
  · rw [lift_snd, ← diagram_comp, cylinderShape, lift_snd, diagram_map_comp]
    exact diagram_twistedArrowIso θ

/-- The ends of the family of diagrams given by a family of spans. -/
private lemma twistedArrow_map_ι₀_cylinderShape_comp (G : A ⊗ shape.obj ⦋1⦌ ⟶ X) :
    twistedArrow.map ι₀ ≫ cylinderShape A ≫ G = twistedArrowFst A ≫ ι₁ ≫ A ◁ left ≫ G := by
  refine twistedArrow_hom_ext fun n y ↦ ?_
  have hy : (ι₀ : A ⟶ A ⊗ Δ[1]).app _ y =
    (y, stdSimplex.objEquiv.symm (n.const ⦋1⦌ 0)) := rfl
  rw [diagram_map_comp, hy, diagram_cylinderShape_comp, diagram_comp, diagram_twistedArrowFst,
    ← Category.assoc, ← Category.assoc _ (A ◁ left)]
  congr 1

private lemma twistedArrow_map_ι₁_cylinderShape_comp (G : A ⊗ shape.obj ⦋1⦌ ⟶ X) :
    twistedArrow.map ι₁ ≫ cylinderShape A ≫ G = twistedArrowFst A ≫ ι₁ ≫ A ◁ right ≫ G := by
  refine twistedArrow_hom_ext fun n y ↦ ?_
  have hy : (ι₁ : A ⟶ A ⊗ Δ[1]).app _ y =
    (y, stdSimplex.objEquiv.symm (n.const ⦋1⦌ 1)) := rfl
  rw [diagram_map_comp, hy, diagram_cylinderShape_comp, diagram_comp, diagram_twistedArrowFst,
    ← Category.assoc, ← Category.assoc _ (A ◁ right)]
  congr 1

namespace unfurling

/-- **The functors of fibres of an unfurling.** Let `u₀` be a family of objects over the start of
the edge `t` of `T`. The pushforward of `u₀` along `t` in the unfurling is obtained by pulling back
along the first leg of the span associated to `t`, and pushing forward along the second. -/
theorem isPushforward [Quasicategory S] [InnerFibration p] (H : IsUnfurlable p g) (t : T _⦋1⦌)
    {v : A ⟶ X} {u₀ : A ⟶ (fiber p (base g (T.δ 1 t)) : SSet)}
    {u₁ : A ⟶ (fiber p (base g (T.δ 0 t)) : SSet)}
    (h₀ : IsPullbackFamily p (yonedaEquiv (left ≫ diagram g t)) v (u₀ ≫ (fiber p _).ι))
    (h₁ : IsPushforward p (yonedaEquiv (right ≫ diagram g t)) v (u₁ ≫ (fiber p _).ι)) :
    IsPushforward (proj p g) t (u₀ ≫ fiberMap p g _ ≫ (fiber (proj p g) _).ι)
      (u₁ ≫ fiberMap p g _ ≫ (fiber (proj p g) _).ι) := by
  obtain ⟨H₀, hp₀, hc₀⟩ := h₀
  obtain ⟨H₁, hp₁, hc₁⟩ := h₁
  obtain ⟨G, hG₀, hG₁⟩ := exists_span H₀ H₁
  have hGp : G ≫ p = snd _ _ ≫ diagram g t := span_hom_ext
    (by rw [reassoc_of% hG₀, hp₀, whiskerLeft_snd_assoc, Equiv.symm_apply_apply])
    (by rw [reassoc_of% hG₁, hp₁, whiskerLeft_snd_assoc, Equiv.symm_apply_apply])
  -- The diagrams in the family have Cartesian vertical edges.
  have hG (a : A _⦋0⦌) {i j l : Fin 2} (h : i ≤ j) (e : j ≤ l) : (Edge.mk' (G.app (op ⦋1⦌)
      (A.σ 0 a, corr.verticalEdge (n := ⦋1⦌) h e))).IsCartesian p := by
    by_cases hjl : j = l
    · subst hjl
      refine ((Edge.isEquivalence_id (G.app _
        (a, ComposableArrows.mk₀ (interval (n := ⦋1⦌) i j h)))).isCartesian p).of_edge_eq ?_
      rw [Edge.id_edge, Edge.mk'_edge, ← σ_naturality_apply]
      refine congrArg (G.app _) (Prod.ext rfl ?_)
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
      fin_cases k <;> rfl
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      obtain rfl : l = 1 := by omega
      refine (hc₀ a).of_edge_eq ?_
      rw [Homotopy.component_edge, ← hG₀, Edge.mk'_edge]
      refine congrArg (G.app _) (Prod.ext (σ_zero_eq_yonedaEquiv_const a).symm ?_)
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
      fin_cases k <;> rfl
  have hw : (cylinderShape A ≫ G) ≫ p =
      twistedArrow.map (snd A Δ[1] ≫ yonedaEquiv.symm t) ≫ g := by
    rw [Category.assoc, hGp, cylinderShape, lift_snd_assoc, Functor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) ((twistedArrowIso.app ⦋1⦌).hom_inv_id_assoc _)
  have hv (n : SimplexCategory) (y : (A ⊗ Δ[1] : SSet.{u}).obj (op n)) :
      HasCartesianVerticalEdges p (diagram (cylinderShape A ≫ G) y) := by
    obtain ⟨a, y⟩ := y
    obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
    rw [diagram_cylinderShape_comp]
    intro i j l h e
    refine (hG (yonedaEquiv.symm a |>.app _ (stdSimplex.obj₀Equiv.symm i))
      (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone e)).of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.mk'_edge, NatTrans.comp_app_apply]
    refine congrArg (G.app _) (Prod.ext ?_ (shape_map_verticalEdge θ h e).symm)
    refine ((yonedaEquiv.symm a).naturality_apply _ _).symm.trans ?_
    exact congrArg ((yonedaEquiv.symm a).app _) (lower_verticalEdge h e).symm
  let K : A ⊗ Δ[1] ⟶ unfurling p g := lift (snd _ _ ≫ yonedaEquiv.symm t) _ hw hv
  have hK : twistedArrow.map K ≫ toTotal p g = cylinderShape A ≫ G :=
    twistedArrow_map_lift_toTotal ..
  have hKc (a : A _⦋0⦌) : (H₁.component a).edge =
      (shapeMap (yonedaEquiv (CartesianMonoidalCategory.lift (const a) (𝟙 Δ[1]) ≫ K))).app _
        (horizontalEdge (n := ⦋1⦌) (i := 0) (j := 1) (l := 1) (by decide) (by decide)) := by
    have hd : shapeMap (yonedaEquiv (CartesianMonoidalCategory.lift (const a) (𝟙 Δ[1]) ≫ K)) =
        diagram (cylinderShape A ≫ G) (yonedaEquiv (const a), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :=
      rfl
    rw [hd, diagram_cylinderShape_comp, Homotopy.component_edge, ← hG₁]
    refine congrArg (G.app _) (Prod.ext ?_ ?_)
    · have hl : lower ⦋1⦌ ≫ yonedaEquiv.symm (yonedaEquiv (const a)) = const a :=
        (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans (comp_const _ _)
      exact (σ_zero_eq_yonedaEquiv_const a).symm.trans
        ((const_app_one a _).symm.trans congr($(hl.symm).app _ _))
    · refine CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
      fin_cases k <;> rfl
  refine ⟨.mk' K (hom_ext ?_ ?_) (hom_ext ?_ ?_), rfl, fun a ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((Edge.ι₀_snd_yonedaEquiv_symm_edge (Edge.mk' t)).trans
      (by rw [Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const]))
  · rw [Functor.map_comp, Category.assoc, hK, twistedArrow_map_ι₀_cylinderShape_comp, hG₀, H₀.h₁,
      Functor.map_comp, Category.assoc, twistedArrow_map_fiberMap_toTotal,
      twistedArrowFst_naturality_assoc]
  · exact (Category.assoc _ _ _).trans ((Edge.ι₁_snd_yonedaEquiv_symm_edge (Edge.mk' t)).trans
      (by rw [Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const]))
  · rw [Functor.map_comp, Category.assoc, hK, twistedArrow_map_ι₁_cylinderShape_comp, hG₁, H₁.h₁,
      Functor.map_comp, Category.assoc, twistedArrow_map_fiberMap_toTotal,
      twistedArrowFst_naturality_assoc]
  · refine H.isCoCartesian_proj _ ((hc₁ a).of_edge_eq ((hKc a).trans ?_))
    rw [Edge.mk'_edge, Homotopy.component_edge]
    rfl

/-- The statement of `SSet.unfurling.isPushforward` for given names of the vertices and edges. -/
theorem isPushforward_of_eq [Quasicategory S] [InnerFibration p] (H : IsUnfurlable p g)
    {t : T _⦋1⦌} {s₀ s₁ : T _⦋0⦌} (hs₀ : T.δ 1 t = s₀) (hs₁ : T.δ 0 t = s₁) {c₀ c₁ : S _⦋0⦌}
    (hc₀ : base g s₀ = c₀) (hc₁ : base g s₁ = c₁) {e₀ e₁ : S _⦋1⦌}
    (he₀ : yonedaEquiv (left ≫ diagram g t) = e₀) (he₁ : yonedaEquiv (right ≫ diagram g t) = e₁)
    {v : A ⟶ X} {u₀ : A ⟶ (fiber p c₀ : SSet)} {u₁ : A ⟶ (fiber p c₁ : SSet)}
    (h₀ : IsPullbackFamily p e₀ v (u₀ ≫ (fiber p _).ι))
    (h₁ : IsPushforward p e₁ v (u₁ ≫ (fiber p _).ι)) :
    IsPushforward (proj p g) t (u₀ ≫ fiberMapOfEq p g hc₀ ≫ (fiber (proj p g) _).ι)
      (u₁ ≫ fiberMapOfEq p g hc₁ ≫ (fiber (proj p g) _).ι) := by
  subst hs₀ hs₁ hc₀ hc₁ he₀ he₁
  rw [fiberMapOfEq_rfl, fiberMapOfEq_rfl]
  exact isPushforward H t h₀ h₁

end unfurling

end SSet
