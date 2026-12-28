/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Unfurling
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.EdgeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation

/-!
# Lifting horns to the unfurling of a map

Let `p : X ⟶ S` be a map of simplicial sets and `g : Tw(T) ⟶ S`. A lifting problem for a horn
inclusion against the projection of the unfurling of `p` along `g` to `T` is the problem to extend a
map from the intervals of the horn to `X` over a given map to `S`, in such a way that the vertical
edges are `p`-Cartesian (`SSet.unfurling.exists_lift_of_shapeMap`).

We also introduce the hypotheses under which the projection is a coCartesian fibration: the images
of the vertical edges have Cartesian lifts, the images of the horizontal edges have coCartesian
lifts, and pushforward along the horizontal edges preserves Cartesian edges over the vertical edges
(`SSet.IsUnfurlable`). They are stated for the simplices of `T` of dimension at most three, and
extended to all simplices here.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {X S T : SSet.{u}}

section Nerve

variable {P : Type u} [PartialOrder P] {x y z : P} {p : X ⟶ S} (s : nerve P ⟶ X)

/-- The edge from `x` to `y` in the nerve of a partial order. -/
private def nerveEdge (h : x ≤ y) :
    (nerve P).Edge (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y) :=
  .mk (nerve.edgeLE h) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

private def nerveCompStruct (h : x ≤ y) (h' : y ≤ z) :
    Edge.CompStruct (nerveEdge h) (nerveEdge h') (nerveEdge (h.trans h')) :=
  .mk (ComposableArrows.mk₂ (homOfLE h) (homOfLE h'))
    (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
    (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
    (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-- Cartesian edges in the image of the nerve of a partial order can be composed. -/
lemma nerve.isCartesian_comp [Quasicategory S] [InnerFibration p] (h : x ≤ y) (h' : y ≤ z)
    (hf : (Edge.mk' (s.app _ (nerve.edgeLE h))).IsCartesian p)
    (hg : (Edge.mk' (s.app _ (nerve.edgeLE h'))).IsCartesian p) :
    (Edge.mk' (s.app _ (nerve.edgeLE (h.trans h')))).IsCartesian p := by
  exact (Edge.IsCartesian.of_compStruct (f := (nerveEdge h).map s) (g := (nerveEdge h').map s)
    (hf.of_edge_eq rfl) (hg.of_edge_eq rfl) ((nerveCompStruct h h').map s)).of_edge_eq rfl

/-- Cancellation of Cartesian edges in the image of the nerve of a partial order. -/
lemma nerve.isCartesian_of_comp [Quasicategory S] [InnerFibration p] (h : x ≤ y) (h' : y ≤ z)
    (hg : (Edge.mk' (s.app _ (nerve.edgeLE h'))).IsCartesian p)
    (hh : (Edge.mk' (s.app _ (nerve.edgeLE (h.trans h')))).IsCartesian p)
    (hl : ∃ f : X _⦋1⦌, X.δ 0 f = X.δ 0 (s.app _ (nerve.edgeLE h)) ∧
      p.app _ f = p.app _ (s.app _ (nerve.edgeLE h)) ∧ (Edge.mk' f).IsCartesian p) :
    (Edge.mk' (s.app _ (nerve.edgeLE h))).IsCartesian p := by
  obtain ⟨f, hf, hf', hfc⟩ := hl
  exact (Edge.IsCartesian.left_of_compStruct_of_exists_lift (f := (nerveEdge h).map s)
    (g := (nerveEdge h').map s) (hg.of_edge_eq rfl) (hh.of_edge_eq rfl)
    ((nerveCompStruct h h').map s)
    ⟨_, .mk f rfl (hf.trans ((nerveEdge h).map s).tgt_eq), hfc.of_edge_eq rfl, hf'⟩).of_edge_eq rfl

end Nerve

namespace corr

variable {n : ℕ} {i j l m : Fin (n + 1)}

/-- The rectangle of intervals with vertices `[i, l]`, `[j, l]`, `[i, m]` and `[j, m]`. -/
def box (h : i ≤ j) (e : j ≤ m) (h' : m ≤ l) : Δ[1] ⊗ Δ[1] ⟶ shape.{u}.obj ⦋n⦌ :=
  rect (n := ⦋n⦌) (SimplexCategory.mkOfLe i j h) (SimplexCategory.mkOfLe m l h') e

variable (s : shape.obj ⦋n⦌ ⟶ X) (h : i ≤ j) (e : j ≤ m) (h' : m ≤ l)

lemma edgeFst_box_zero_edge :
    (square.edgeFst (box h e h' ≫ s) 0).edge =
      s.app _ (horizontalEdge (n := ⦋n⦌) h (e.trans h')) := by
  rw [square.edgeFst_edge, ← Category.assoc, yonedaEquiv_comp]
  exact congrArg (s.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

lemma edgeFst_box_one_edge :
    (square.edgeFst (box h e h' ≫ s) 1).edge = s.app _ (horizontalEdge (n := ⦋n⦌) h e) := by
  rw [square.edgeFst_edge, ← Category.assoc, yonedaEquiv_comp]
  exact congrArg (s.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

lemma edgeSnd_box_zero_edge :
    (square.edgeSnd (box h e h' ≫ s) 0).edge =
      s.app _ (corr.verticalEdge (n := ⦋n⦌) (h.trans e) h') := by
  rw [square.edgeSnd_edge, ← Category.assoc, yonedaEquiv_comp]
  exact congrArg (s.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

lemma edgeSnd_box_one_edge :
    (square.edgeSnd (box h e h' ≫ s) 1).edge = s.app _ (corr.verticalEdge (n := ⦋n⦌) e h') := by
  rw [square.edgeSnd_edge, ← Category.assoc, yonedaEquiv_comp]
  exact congrArg (s.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

end corr

open corr

/-- The hypotheses under which the unfurling of `p : X ⟶ S` along `g : Tw(T) ⟶ S` is a coCartesian
fibration over `T`: the edges of `S` which decrease the upper endpoint of an interval have
Cartesian lifts, the edges which increase the lower endpoint have coCartesian lifts, and
pushforward along the latter preserves Cartesian edges over the former. -/
structure IsUnfurlable (p : X ⟶ S) (g : twistedArrow.obj T ⟶ S) : Prop where
  /-- The edge from `[0, 2]` to `[0, 1]` has Cartesian lifts with any given target. -/
  exists_isCartesian_lift (t : T _⦋2⦌) (x : X _⦋0⦌)
    (hx : p.app _ x = S.δ 0 ((diagram g t).app _
      (corr.verticalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide)))) :
    ∃ f : X _⦋1⦌, X.δ 0 f = x ∧ p.app _ f = (diagram g t).app _
      (corr.verticalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide)) ∧
        (Edge.mk' f).IsCartesian p
  /-- The edge from `[0, 2]` to `[1, 2]` has coCartesian lifts with any given source. -/
  exists_isCoCartesian_lift (t : T _⦋2⦌) (x : X _⦋0⦌)
    (hx : p.app _ x = S.δ 1 ((diagram g t).app _
      (horizontalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide)))) :
    ∃ f : X _⦋1⦌, X.δ 1 f = x ∧ p.app _ f = (diagram g t).app _
      (horizontalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide)) ∧
        (Edge.mk' f).IsCoCartesian p
  /-- Pushforward along the edges from `[0, 3]` to `[1, 3]` and from `[0, 2]` to `[1, 2]` preserves
  Cartesian edges. -/
  pushforward (t : T _⦋3⦌) : PushforwardPreservesCartesian p
    (box (n := 3) (i := 0) (j := 1) (m := 2) (l := 3) (by decide) (by decide) (by decide) ≫
      diagram g t)

namespace IsUnfurlable

variable {p : X ⟶ S} {g : twistedArrow.obj T ⟶ S} (H : IsUnfurlable p g) {n : ℕ} (t : T _⦋n⦌)
  {i j l m : Fin (n + 1)}

include H

/-- The edges which decrease the upper endpoint of an interval have Cartesian lifts. -/
lemma exists_vertical_lift (h : i ≤ j) (e : j ≤ l) (x : X _⦋0⦌)
    (hx : p.app _ x = S.δ 0 ((diagram g t).app _ (corr.verticalEdge (n := ⦋n⦌) h e))) :
    ∃ f : X _⦋1⦌, X.δ 0 f = x ∧
      p.app _ f = (diagram g t).app _ (corr.verticalEdge (n := ⦋n⦌) h e) ∧
        (Edge.mk' f).IsCartesian p := by
  have := H.exists_isCartesian_lift (T.map (SimplexCategory.mkOfLeComp i j l h e).op t) x
  have hv := congrArg ((diagram g t).app _) (shape_map_verticalEdge.{u}
    (SimplexCategory.mkOfLeComp i j l h e) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
  rw [diagram_map] at this
  exact hv ▸ this (hx.trans (congrArg (S.δ 0) hv.symm))

/-- The edges which increase the lower endpoint of an interval have coCartesian lifts. -/
lemma exists_horizontal_lift (h : i ≤ j) (e : j ≤ l) (x : X _⦋0⦌)
    (hx : p.app _ x = S.δ 1 ((diagram g t).app _ (horizontalEdge (n := ⦋n⦌) h e))) :
    ∃ f : X _⦋1⦌, X.δ 1 f = x ∧
      p.app _ f = (diagram g t).app _ (horizontalEdge (n := ⦋n⦌) h e) ∧
        (Edge.mk' f).IsCoCartesian p := by
  have := H.exists_isCoCartesian_lift (T.map (SimplexCategory.mkOfLeComp i j l h e).op t) x
  have hv := congrArg ((diagram g t).app _) (shape_map_horizontalEdge.{u}
    (SimplexCategory.mkOfLeComp i j l h e) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
  rw [diagram_map] at this
  exact hv ▸ this (hx.trans (congrArg (S.δ 1) hv.symm))

lemma pushforward_box (h : i ≤ j) (e : j ≤ m) (h' : m ≤ l) :
    PushforwardPreservesCartesian p (box h e h' ≫ diagram g t) := by
  let θ : ⦋3⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨![i, j, m, l], by
    rw [Fin.monotone_iff_le_succ]
    intro k
    fin_cases k
    exacts [h, e, h']⟩
  have := H.pushforward (T.map θ.op t)
  rw [diagram_map, ← Category.assoc] at this
  convert! this using 2
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
  obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
  fin_cases v₁ <;> fin_cases v₂ <;> rfl

variable {s : shape.obj ⦋n⦌ ⟶ X} (hs : s ≫ p = diagram g t)

include hs

/-- Pushforward along the edges which increase the lower endpoint of an interval preserves
Cartesian edges over the edges which decrease the upper endpoint. -/
lemma isCartesian_verticalEdge (h : i ≤ j) (e : j ≤ m) (h' : m ≤ l)
    (h₀ : (Edge.mk' (s.app _ (horizontalEdge (n := ⦋n⦌) h (e.trans h')))).IsCoCartesian p)
    (h₁ : (Edge.mk' (s.app _ (horizontalEdge (n := ⦋n⦌) h e))).IsCoCartesian p)
    (h₂ : (Edge.mk' (s.app _ (corr.verticalEdge (n := ⦋n⦌) (h.trans e) h'))).IsCartesian p) :
    (Edge.mk' (s.app _ (corr.verticalEdge (n := ⦋n⦌) e h'))).IsCartesian p :=
  (H.pushforward_box t h e h' (box h e h' ≫ s) (by rw [Category.assoc, hs])
    (Fin.forall_fin_two.2 ⟨h₀.of_edge_eq (edgeFst_box_zero_edge s h e h').symm,
      h₁.of_edge_eq (edgeFst_box_one_edge s h e h').symm⟩)
    (h₂.of_edge_eq (edgeSnd_box_zero_edge s h e h').symm)).of_edge_eq
      (edgeSnd_box_one_edge s h e h')

/-- In a diagram with Cartesian vertical edges, the edge from `[i, l]` to `[j, l]` is coCartesian if
the edge from `[i, m]` to `[j, m]` is coCartesian for some `m ≤ l`. -/
lemma isCoCartesian_horizontalEdge [Quasicategory S] [InnerFibration p]
    (hc : HasCartesianVerticalEdges p s) (h : i ≤ j) (e : j ≤ m) (h' : m ≤ l)
    (h₁ : (Edge.mk' (s.app _ (horizontalEdge (n := ⦋n⦌) h e))).IsCoCartesian p) :
    (Edge.mk' (s.app _ (horizontalEdge (n := ⦋n⦌) h (e.trans h')))).IsCoCartesian p := by
  have hb : (box h e h' ≫ s) ≫ p = box h e h' ≫ diagram g t := by rw [Category.assoc, hs]
  have he := edgeFst_box_zero_edge s h e h'
  refine ((H.pushforward_box t h e h').isCoCartesian_edgeFst_zero hb ?_ ?_
    (h₁.of_edge_eq (edgeFst_box_one_edge s h e h').symm)).of_edge_eq he
  · have hpe (e₀ : (shape.obj ⦋n⦌) _⦋1⦌) : p.app _ (s.app _ e₀) = (diagram g t).app _ e₀ :=
      ConcreteCategory.congr_hom (congr_app hs _) e₀
    obtain ⟨f, hf, hf', hfc⟩ := H.exists_horizontal_lift t h (e.trans h')
      (X.δ 1 (s.app _ (horizontalEdge (n := ⦋n⦌) h (e.trans h')))) (by
        rw [δ_naturality_apply, hpe])
    refine ⟨_, .mk f (hf.trans ?_) rfl, hfc.of_edge_eq rfl, ?_⟩
    · rw [← he]
      exact (square.edgeFst (box h e h' ≫ s) 0).src_eq
    · exact hf'.trans ((hpe _).symm.trans (congrArg (p.app _) he.symm))
  · exact Fin.forall_fin_two.2 ⟨
      (hc (h.trans e) h').of_edge_eq (edgeSnd_box_zero_edge s h e h').symm,
      (hc e h').of_edge_eq (edgeSnd_box_one_edge s h e h').symm⟩

end IsUnfurlable

namespace corr

variable {n N : ℕ} {k : Fin (N + 1)}

/-- A chain of intervals whose endpoints are vertices of a simplex `y` of a horn is a chain of
twisted arrows of the horn, on which maps are given by their diagram on `y`. -/
lemma exists_hornInclusion_app_eq (y : (Λ[N, k] : SSet.{u}) _⦋n⦌) {d : ℕ}
    (v : (shape.{u}.obj ⦋n⦌) _⦋d⦌) :
    ∃ z : (twistedArrow.obj (Λ[N, k] : SSet.{u})) _⦋d⦌,
      (hornInclusion k).app _ z = (shape.map (stdSimplex.objEquiv y.val)).app _ v ∧
        ∀ {C : SSet.{u}} (f : twistedArrow.obj (Λ[N, k] : SSet.{u}) ⟶ C),
          f.app _ z = (diagram f y).app _ v := by
  obtain ⟨r, hr, h⟩ := (mem_horn_iff_notMem_range (d := n) y.val k).mp y.property
  have hv : (shape.map (stdSimplex.objEquiv y.val)).app _ v ∈
      (Subcomplex.range (hornInclusion.{u} k)).obj _ := by
    rw [range_hornInclusion]
    exact ⟨r, hr, fun i ↦ ⟨fun e ↦ h ⟨_, e⟩, fun e ↦ h ⟨_, e⟩⟩⟩
  obtain ⟨z, hz⟩ := hv
  refine ⟨z, hz, fun f ↦ ?_⟩
  have := comp_eq_diagram f y (yonedaEquiv.symm v) (yonedaEquiv.symm z)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hz])
  rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp] at this
  exact yonedaEquiv.symm.injective this

/-- The restriction of a diagram on all intervals to the intervals of a simplex of a horn. -/
lemma shape_map_comp_eq_diagram {C : SSet.{u}} {f : twistedArrow.obj (Λ[N, k] : SSet.{u}) ⟶ C}
    {l : shape.obj ⦋N⦌ ⟶ C} (hl : hornInclusion k ≫ l = f) (y : (Λ[N, k] : SSet.{u}) _⦋n⦌) :
    shape.map (stdSimplex.objEquiv y.val) ≫ l = diagram f y := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_)
  obtain ⟨z, hz, hz'⟩ := exists_hornInclusion_app_eq y v
  rw [← hz' f, ← hl]
  exact congrArg (l.app _) hz.symm

end corr

namespace unfurling

variable {p : X ⟶ S} {g : twistedArrow.obj T ⟶ S} {N : ℕ} {k : Fin (N + 1)}

/-- The interval diagram of a horn in the unfurling. -/
abbrev hornDiagram (σ₀ : (Λ[N, k] : SSet) ⟶ unfurling p g) :
    twistedArrow.obj (Λ[N, k] : SSet.{u}) ⟶ X :=
  twistedArrow.map σ₀ ≫ toTotal p g

lemma diagram_hornDiagram (σ₀ : (Λ[N, k] : SSet) ⟶ unfurling p g) {n : ℕ}
    (y : (Λ[N, k] : SSet.{u}) _⦋n⦌) : diagram (hornDiagram σ₀) y = shapeMap (σ₀.app _ y) := by
  rw [diagram_map_comp, diagram_toTotal]

lemma hornDiagram_comp {σ₀ : (Λ[N, k] : SSet) ⟶ unfurling p g} {τ : Δ[N] ⟶ T}
    (h : σ₀ ≫ proj p g = Λ[N, k].ι ≫ τ) :
    hornDiagram σ₀ ≫ p = hornInclusion k ≫ diagram g (yonedaEquiv τ) := by
  refine twistedArrow_hom_ext fun n y ↦ ?_
  rw [hornInclusion_comp, diagram_map_comp, diagram_twistedArrowIso_hom_comp, ← diagram_map,
    hornDiagram, Category.assoc, toTotal_comp, diagram_map_comp, diagram_map_comp]
  congr 1
  refine (ConcreteCategory.congr_hom (congr_app h (op n)) y).trans ?_
  refine Eq.trans ?_ (yonedaEquiv_symm_app (yonedaEquiv τ) _)
  rw [Equiv.symm_apply_apply]
  rfl

/-- The simplex of the unfurling given by a simplex `t` of `T` and a lift of its interval diagram
to `X` with Cartesian vertical edges. -/
def mk {n : ℕ} (t : T _⦋n⦌) (l : shape.obj ⦋n⦌ ⟶ X) (hp : l ≫ p = diagram g t)
    (hc : HasCartesianVerticalEdges p l) : (unfurling p g) _⦋n⦌ := ⟨(t, l), hp, hc⟩

/-- A lifting problem for a horn inclusion against the projection of the unfurling is solved by an
extension of the interval diagram of the horn, over the interval diagram of the given simplex, with
Cartesian vertical edges. -/
lemma exists_lift_of_shapeMap {σ₀ : (Λ[N, k] : SSet) ⟶ unfurling p g} {τ : Δ[N] ⟶ T}
    (h : σ₀ ≫ proj p g = Λ[N, k].ι ≫ τ) (l : shape.obj ⦋N⦌ ⟶ X)
    (hl : hornInclusion k ≫ l = hornDiagram σ₀) (hp : l ≫ p = diagram g (yonedaEquiv τ))
    (hc : HasCartesianVerticalEdges p l) :
    ∃ σ : Δ[N] ⟶ unfurling p g, Λ[N, k].ι ≫ σ = σ₀ ∧ σ ≫ proj p g = τ := by
  have hτ : yonedaEquiv.symm (mk (yonedaEquiv τ) l hp hc) ≫ proj p g = τ := by
    rw [yonedaEquiv_symm_comp]
    exact yonedaEquiv.symm_apply_apply τ
  refine ⟨yonedaEquiv.symm (mk (yonedaEquiv τ) l hp hc), ?_, hτ⟩
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ext ?_ ?_)
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h (op ⦋n⦌)) y).symm
    exact ConcreteCategory.congr_hom (congr_app hτ _) y.val
  · refine Eq.trans ?_ ((shape_map_comp_eq_diagram hl y).trans (diagram_hornDiagram σ₀ y))
    exact congrArg shapeMap (yonedaEquiv_symm_app _ y.val)

/-- The vertical edges of the interval diagram of a horn are Cartesian. -/
lemma exists_verticalEdge (σ₀ : (Λ[N, k] : SSet) ⟶ unfurling p g) {i j l r : Fin (N + 1)}
    (h : i ≤ j) (e : j ≤ l) (hr : r ≠ k) (hi : i ≠ r) (hj : j ≠ r) (hl : l ≠ r) :
    ∃ z : (twistedArrow.obj (Λ[N, k] : SSet.{u})) _⦋1⦌,
      (hornInclusion k).app _ z = corr.verticalEdge (n := ⦋N⦌) h e ∧
        (Edge.mk' ((hornDiagram σ₀).app _ z)).IsCartesian p := by
  let y : (Λ[N, k] : SSet.{u}) _⦋2⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp i j l h e),
      (mem_horn_iff_notMem_range (d := 2) _ k).mpr ⟨r, hr, by
        rintro ⟨c, hc⟩
        fin_cases c
        exacts [hi hc, hj hc, hl hc]⟩⟩
  obtain ⟨z, hz, hz'⟩ := exists_hornInclusion_app_eq y
    (corr.verticalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
  refine ⟨z, hz.trans (shape_map_verticalEdge _ _ _), ?_⟩
  rw [hz' (hornDiagram σ₀), diagram_hornDiagram]
  exact hasCartesianVerticalEdges_shapeMap _ _ _

end unfurling

end SSet
