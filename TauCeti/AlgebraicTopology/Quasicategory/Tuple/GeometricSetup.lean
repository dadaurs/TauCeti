/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Pullback
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Reindex
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.OfBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian

/-!
# The geometric setup on tuples

Let `E` be a geometric setup on a quasicategory `C`. The maps of finite tuples of objects of `C`
which lie over isomorphisms of finite pointed sets and whose components lie in `E` form a geometric
setup on the quasicategory of tuples (`SSet.tuple.isGeometricSetup_edges`). The `∞`-operad of
correspondences in `(C, E)` is obtained from the correspondences in this geometric setup.

The point is the existence of pullbacks. Let `f : X ⟶ Z` be a map of tuples as above. If all its
components are equivalences, `f` is an equivalence (`SSet.tuple.isEquivalence_of_component`).
In general let `w` be an element of `Z` and consider the square

```
  X ⟶ X_w
  |     |
  v     v
  Z ⟶ Z_w
```

whose horizontal maps are the projections and whose right-hand map is the component of `f` at `w`
(`SSet.tuple.exists_square_factorization`). Then `f` factors as `X ⟶ P ⟶ Z`, where `P` is the
pullback of the square. The component of `f` at `w` admits base changes because maps to a tuple with
one component send every component to at most one component, hence so does `P ⟶ Z`. The map
`X ⟶ P` is an equivalence at `w` and has the same components as `f` elsewhere, so we conclude by
induction on the number of components of `f` which are not equivalences
(`SSet.tuple.edges_induction`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet

namespace tuple

open finPointedOp

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- A map of tuples over an isomorphism of finite pointed sets is an equivalence if its components
are equivalences. -/
theorem isEquivalence_of_component {f : (tuple C) _⦋1⦌}
    (hf : (Edge.mk' ((proj C).app _ f)).IsEquivalence)
    (h : ∀ a ha, (Edge.mk' (component f a ha)).IsEquivalence) : (Edge.mk' f).IsEquivalence := by
  let c : join Δ[0] Δ[0] ⟶ tuple C := (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f
  have hp (p : (Δ[0] : SSet.{u}) _⦋0⦌) : p = conePoint :=
    stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have hc : c.app _ (join.mixed conePoint conePoint) = f := by
    have : (yonedaEquiv.symm conePoint : Δ[0] ⟶ (Δ[0] : SSet.{u})) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [join.mixed, ← yonedaEquiv_comp, this, join.map_id, Category.comp_id,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hb : (c ≫ proj C).app _ (join.mixed conePoint conePoint) = (proj C).app _ f := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hc]
  have hδ₀ : finPointedOp.δ 0 ((proj C).app _ f) =
      (c ≫ proj C).app _ ((join.inr _ _).app _ conePoint) := by
    rw [← hb, ← δ_naturality_apply, join.δ_zero_mixed]
  have hS (x) (hx : IsElement (c ≫ proj C) x) : ∃ S : Coordinate (c ≫ proj C) x,
      IsLimitCone (S.cone c rfl) := by
    have h₁ : IsValid (finPointedOp.δ 1 ((proj C).app _ f)) x := by
      rw [← hb, ← δ_naturality_apply, join.δ_one_mixed, IsValid, ← σ_naturality_apply,
        ← σ_naturality_apply]
      refine Eq.trans (congrArg (edgeAct · x) ?_) hx.1
      refine congrArg ((c ≫ proj C).app _) (congrArg ((join.inl _ _).app _) ?_)
      exact stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨a, ha, hax⟩ := exists_isValid_edgeAct_eq hf h₁
    let S : Coordinate (c ≫ proj C) x := Coordinate.ofMono (𝟙 _) (fun _ s _ ↦ ⟨s, rfl⟩)
      (fun _ ↦ a) hx (fun p l ↦ by
        obtain rfl := hp p
        obtain rfl := hp l
        exact (congrArg (edgeAct · a) hb).trans hax)
      (fun p k a' ha' hk ↦ ⟨k, rfl, by
        obtain rfl := hp p
        obtain rfl := hp k
        rw [← hδ₀] at ha'
        rw [hb] at hk
        exact eq_of_edgeAct_eq hf ha ha' (hax.trans hk.symm)⟩)
    refine ⟨S, (isLimitCone_iff_of_point (S.cone c rfl) conePoint).2 ?_⟩
    have hn : edgeAct ((proj C).app _ (c.app _ (join.mixed conePoint conePoint))) a ≠ 0 := by
      rw [hc, hax]
      exact hx.2
    have := (S.cone_app_mixed c rfl conePoint conePoint hn).trans (component_congr hc rfl hn)
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.mk' _) this).2
      (h a (by rw [hax]; exact hx.2))
  choose S hS using hS
  have H := isLimitCone_of_coordinate (c := c) ((isLimitCone_iff_of_point _ conePoint).2
    (by rwa [hb])) S rfl hS
  rwa [isLimitCone_iff_of_point _ conePoint, hc] at H

/-- Pullbacks along maps which change one component, for given edges into a tuple. -/
lemma exists_isPullbackSquare_of_edge (hE : IsGeometricSetup C E) {x y z : (tuple C) _⦋0⦌}
    (g : (tuple C).Edge x z) (f : (tuple C).Edge y z) (hf : f.edge ∈ edges E)
    (hg : ∀ w w', IsValid ((proj C).app _ z) w → IsValid ((proj C).app _ z) w' →
      edgeAct ((proj C).app _ g.edge) w = edgeAct ((proj C).app _ g.edge) w' →
      edgeAct ((proj C).app _ g.edge) w ≠ 0 → w = w') :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ tuple C, (square.edgeSnd s 1).edge = g.edge ∧
      (square.edgeFst s 1).edge = f.edge ∧ (square.edgeFst s 0).edge ∈ edges E ∧
      IsPullbackSquare s ∧
      (∀ a h, (∀ w, edgeAct ((proj C).app _ g.edge) w ≠
          edgeAct (finPointedOp.σ 0 ((proj C).app _ x)) a) →
        (Edge.mk' (component (square.edgeFst s 0).edge a h)).IsEquivalence) ∧
      ((∀ a h, (Edge.mk' (component g.edge a h)).IsEquivalence) →
        ∀ a h, (Edge.mk' (component (square.edgeSnd s 0).edge a h)).IsEquivalence) ∧
      ∀ {D : SSet.{u}} [Quasicategory D] {F : Set (D _⦋1⦌)} (φ : C ⟶ D),
        IsGeometricSetupHom E F φ → IsPullbackSquare (s ≫ map φ) := by
  have w : stdSimplex.δ 0 ≫ yonedaEquiv.symm g.edge = stdSimplex.δ 0 ≫ yonedaEquiv.symm f.edge := by
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, f.tgt_eq, g.tgt_eq]
  let q : (Λ[2, 2] : SSet.{u}) ⟶ tuple C := horn₂₂.isPushout.desc _ _ w
  have h₁ : yonedaEquiv (horn₂₂.ι₀₂ ≫ q) = g.edge := by
    rw [horn₂₂.isPushout.inl_desc, Equiv.apply_symm_apply]
  have h₂ : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) = f.edge := by
    rw [horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply]
  have hz : q.app _ (horn.const 0 2 2 _) = z := by
    rw [← horn₂₂.δ_zero_yonedaEquiv_ι₀₂, δ_naturality_apply, ← yonedaEquiv_comp, h₁, g.tgt_eq]
  have hx : q.app _ (horn.const 0 2 0 _) = x := by
    rw [← horn₂₂.δ_one_yonedaEquiv_ι₀₂, δ_naturality_apply, ← yonedaEquiv_comp, h₁, g.src_eq]
  obtain ⟨s, hs, hp, hsE, h₃, h₄, h₅⟩ := exists_isPullbackSquare_of_injective hE q (h₂ ▸ hf)
    (by rwa [hz, h₁])
  rw [h₁, hx] at h₃
  rw [h₁] at h₄
  refine ⟨s, ?_, ?_, hsE, hp, h₃, h₄, h₅⟩
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hs, h₁]
  · rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hs, h₂]

omit [Quasicategory C] in
/-- `exists_factorization` in terms of edges: a map `f` of tuples and an element `w` of its target
which is not sent to the basepoint are part of a commutative square whose other edges are the
projections to the components at `w` and `f w`, and the component of `f` at `w`. -/
lemma exists_square_factorization {x z : (tuple C) _⦋0⦌} (f : (tuple C).Edge x z) {w : ℕ}
    (hw : IsValid ((proj C).app _ z) w) (hfw : edgeAct ((proj C).app _ f.edge) w ≠ 0) :
    ∃ (x₀ z₀ : (tuple C) _⦋0⦌) (π : (tuple C).Edge z z₀) (ρ : (tuple C).Edge x x₀)
      (f₀ : (tuple C).Edge x₀ z₀) (k : (tuple C).Edge x z₀),
      Nonempty (Edge.CompStruct f π k) ∧ Nonempty (Edge.CompStruct ρ f₀ k) ∧
      edgeAct ((proj C).app _ π.edge) 1 = w ∧
      (∀ a, IsValid ((proj C).app _ z₀) a → a ≠ 0 → a = 1) ∧
      (∀ a h, (Edge.mk' (component π.edge a h)).IsEquivalence) ∧
      edgeAct ((proj C).app _ ρ.edge) 1 = edgeAct ((proj C).app _ f.edge) w ∧
      (∀ a h, (Edge.mk' (component ρ.edge a h)).IsEquivalence) ∧
      (Edge.mk' ((proj C).app _ f₀.edge)).IsEquivalence ∧
      ∀ a h, component f₀.edge a h = component f.edge w hfw := by
  obtain ⟨A, B, hA, hAB, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_factorization f.edge
    (by rwa [← δ_naturality_apply, f.tgt_eq]) hfw
  obtain ⟨_, _, _, f', π, k, t, rfl⟩ := Edge.CompStruct.exists_of_simplex A
  obtain ⟨_, _, _, ρ, f₀, k', t', rfl⟩ := Edge.CompStruct.exists_of_simplex B
  rw [t.d₂] at hA
  rw [t.d₁, t'.d₁] at hAB
  rw [t.d₀] at h₁ h₂
  rw [t'.d₂] at h₄
  rw [t'.d₀] at h₆
  have hπ (a h) : (Edge.mk' (component π.edge a h)).IsEquivalence := by
    have := h₃ a (by rwa [t.d₀])
    rwa [component_congr t.d₀ rfl] at this
  have hρ (a h) : (Edge.mk' (component ρ.edge a h)).IsEquivalence := by
    have := h₅ a (by rwa [t'.d₂])
    rwa [component_congr t'.d₂ rfl] at this
  have hf₀ (a h) : component f₀.edge a h = component f.edge w hfw :=
    (component_congr t'.d₀.symm rfl h).trans (h₇ a _)
  obtain rfl := f'.src_eq.symm.trans ((congrArg _ hA).trans f.src_eq)
  obtain rfl := f'.tgt_eq.symm.trans ((congrArg _ hA).trans f.tgt_eq)
  obtain rfl := k'.src_eq.symm.trans ((congrArg _ hAB.symm).trans k.src_eq)
  obtain rfl := k'.tgt_eq.symm.trans ((congrArg _ hAB.symm).trans k.tgt_eq)
  obtain rfl := Edge.ext hA
  obtain rfl := Edge.ext hAB
  rw [← δ_naturality_apply, π.tgt_eq] at h₂
  exact ⟨_, _, π, ρ, f₀, k, ⟨t⟩, ⟨t'⟩, h₁, h₂, hπ, h₄, hρ, h₆, hf₀⟩

/-- Two out of three for the components of maps of tuples. -/
lemma isEquivalence_component_left {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y}
    {g : (tuple C).Edge y z} {k : (tuple C).Edge x z} (t : Edge.CompStruct f g k) {a b : ℕ}
    (hb : edgeAct ((proj C).app _ f.edge) b ≠ 0)
    (hab : edgeAct ((proj C).app _ g.edge) a = edgeAct ((proj C).app _ (Edge.id y).edge) b)
    (hg : ∀ h, (Edge.mk' (component g.edge a h)).IsEquivalence)
    (hk : ∀ h, (Edge.mk' (component k.edge a h)).IsEquivalence) :
    (Edge.mk' (component f.edge b hb)).IsEquivalence := by
  have hf' : edgeAct ((proj C).app _ f.edge) (edgeAct ((proj C).app _ (Edge.id y).edge) b) =
      edgeAct ((proj C).app _ f.edge) b :=
    edgeAct_edgeAct ((Edge.CompStruct.compId f).map (proj C)) b
  have hka : edgeAct ((proj C).app _ k.edge) a ≠ 0 := fun h0 ↦ hb (by
    rw [← hf', ← hab]
    exact (edgeAct_edgeAct (t.map (proj C)) a).trans h0)
  obtain ⟨s, h₀, h₂, hs₂, hs₀, hs₁⟩ := exists_component_of_compStruct t a hka
  obtain ⟨_, _, _, f', g', k', t', rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t'.d₂] at hs₂
  rw [t'.d₀] at hs₀
  rw [t'.d₁] at hs₁
  have := t'.isEquivalence₀₁ ((Edge.isEquivalence_iff_of_edge_eq hs₀).2 (hg h₀))
    ((Edge.isEquivalence_iff_of_edge_eq hs₁).2 (hk hka))
  rw [component_congr rfl hab, component_edgeAct_id f b _ hb] at hs₂
  exact (Edge.isEquivalence_iff_of_edge_eq hs₂).1 this

omit [Quasicategory C] in
/-- If the target of a map of tuples has at most one component, then at most one component of the
target is sent to a given component of the source. -/
lemma eq_of_forall_eq_one {y z : (tuple C) _⦋0⦌} (hz : ∀ a, IsValid ((proj C).app _ z) a → a ≠ 0 →
      a = 1) (g : (tuple C).Edge y z) (v v' : ℕ) (hv : IsValid ((proj C).app _ z) v)
    (hv' : IsValid ((proj C).app _ z) v')
    (e : edgeAct ((proj C).app _ g.edge) v = edgeAct ((proj C).app _ g.edge) v')
    (e0 : edgeAct ((proj C).app _ g.edge) v ≠ 0) : v = v' :=
  (hz v hv fun h ↦ e0 (by rw [h, edgeAct_zero])).trans
    (hz v' hv' fun h ↦ e0 (by rw [e, h, edgeAct_zero])).symm

/-- The induction step for `SSet.tuple.edges_induction`, by induction on a finite set `S`
containing the elements of the source at which the component is not an equivalence. -/
private theorem edges_induction_of_finset (hE : IsGeometricSetup C E) {P : (tuple C) _⦋1⦌ → Prop}
    (equivalence : ∀ {x y : (tuple C) _⦋0⦌} (e : (tuple C).Edge x y), e.IsEquivalence → P e.edge)
    (comp : ∀ {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} {g : (tuple C).Edge y z}
      {h : (tuple C).Edge x z}, Edge.CompStruct f g h → f.edge ∈ edges E → g.edge ∈ edges E →
        P f.edge → P g.edge → P h.edge)
    (pullback : ∀ {s : Δ[1] ⊗ Δ[1] ⟶ tuple C}, IsPullbackSquare s →
      (square.edgeFst s 1).edge ∈ edges E →
      (∀ a, IsValid ((proj C).app _ (square.vertex s 1 1)) a → a ≠ 0 → a = 1) →
      (square.edgeFst s 0).edge ∈ edges E →
      (∃ w, ∀ a h, a ≠ w → (Edge.mk' (component (square.edgeFst s 0).edge a h)).IsEquivalence) →
        P (square.edgeFst s 0).edge) (S : Finset ℕ) :
    ∀ {x z : (tuple C) _⦋0⦌} (f : (tuple C).Edge x z), f.edge ∈ edges E →
      (∀ a h, edgeAct ((proj C).app _ f.edge) a ∉ S →
        (Edge.mk' (component f.edge a h)).IsEquivalence) → P f.edge := by
  induction S using Finset.induction_on with
  | empty =>
    intro x z f hf h
    exact equivalence f ((Edge.isEquivalence_mk'_edge_iff f).1
      (isEquivalence_of_component hf.1 fun a ha ↦ h a ha (Finset.notMem_empty _)))
  | insert y₀ S _ ih =>
    intro x z f hf h
    by_cases H : ∃ w, IsValid ((proj C).app _ z) w ∧ edgeAct ((proj C).app _ f.edge) w = y₀ ∧ y₀ ≠ 0
    swap
    · refine ih f hf fun a ha haS ↦ h a ha fun hm ↦ ?_
      obtain h' | h' := Finset.mem_insert.1 hm
      · refine H ⟨edgeAct ((proj C).app _ (Edge.id z).edge) a, ?_, ?_, h' ▸ ha⟩
        · exact isValid_iff.2 (edgeAct_id_edgeAct ((Edge.id z).map (proj C)) a)
        · exact (edgeAct_edgeAct ((Edge.CompStruct.compId f).map (proj C)) a).trans h'
      · exact haS h'
    obtain ⟨w, hw, hfw, hy₀⟩ := H
    have hfw' : edgeAct ((proj C).app _ f.edge) w ≠ 0 := hfw ▸ hy₀
    obtain ⟨x₀, z₀, π, ρ, f₀, k, ⟨tA⟩, ⟨tB⟩, hπ, hz₀, hπe, hρ, hρe, hf₀, hf₀c⟩ :=
      exists_square_factorization f hw hfw'
    have hf₀E : f₀.edge ∈ edges E := ⟨hf₀, fun a ha ↦ hf₀c a ha ▸ hf.2 _ _⟩
    -- The component of `f` at `w` has the property, and so does its pullback along `π`.
    obtain ⟨s, h₁, h₂, h₃, hs, h₄, h₅, -⟩ := exists_isPullbackSquare_of_edge hE π f₀ hf₀E
      (eq_of_forall_eq_one hz₀ π)
    have hs₁ : square.vertex s 1 1 = z₀ := by rw [← (square.edgeSnd s 1).tgt_eq, h₁, π.tgt_eq]
    have hpb := pullback hs (h₂ ▸ hf₀E) (hs₁ ▸ hz₀) h₃ ⟨w, fun a ha haw ↦ h₄ a ha fun v hv ↦ haw ?_⟩
    swap
    · have ha' := isValid_of_edgeAct_ne_zero _ ha
      rw [← δ_naturality_apply, (square.edgeFst s 0).tgt_eq, ← (square.edgeSnd s 1).src_eq, h₁,
        π.src_eq] at ha'
      have hv' : edgeAct ((proj C).app _ π.edge) (edgeAct (Edge.id ((proj C).app _ z₀)).edge v) =
          edgeAct ((proj C).app _ π.edge) v := edgeAct_edgeAct (.compId (π.map (proj C))) v
      have h1 : edgeAct (Edge.id ((proj C).app _ z₀)).edge v = 1 := by
        refine hz₀ _ (isValid_iff.2 (edgeAct_id_edgeAct (Edge.id _) v)) fun h0 ↦ ha ?_
        rw [← ha', ← hv, ← hv', h0, edgeAct_zero, edgeAct_zero]
      rw [← ha', ← hv, ← hv', h1, hπ]
    let p : (tuple C).Edge (square.vertex s 0 0) z := (square.edgeFst s 0).ofEq rfl
      (by rw [← (square.edgeSnd s 1).src_eq, h₁, π.src_eq])
    let t : (tuple C).Edge (square.vertex s 0 0) x₀ := (square.edgeSnd s 0).ofEq rfl
      (by rw [← (square.edgeFst s 1).src_eq, h₂, f₀.src_eq])
    have hp : p.edge = (square.edgeFst s 0).edge := rfl
    have ht : t.edge = (square.edgeSnd s 0).edge := rfl
    simp only [← hp, ← ht] at h₃ h₄ h₅ hpb
    obtain ⟨τ, -, -, hτ₁, hτ₂, hτ₃, hτ₄⟩ := tA.exists_square tB
    obtain ⟨e, ⟨T⟩, ⟨T'⟩⟩ := hs.exists_compStruct (hτ₄.trans h₂.symm) (hτ₂.trans h₁.symm)
      hτ₁ hτ₃ hp.symm ht.symm
    have heE : e.edge ∈ edges E := edges_cancel hE.mem_of_postcomp T h₃ hf
    refine comp T heE h₃ (ih e heE fun b hb hbS ↦ ?_) hpb
    have hid : edgeAct ((proj C).app _ e.edge)
        (edgeAct ((proj C).app _ (Edge.id (square.vertex s 0 0)).edge) b) =
        edgeAct ((proj C).app _ e.edge) b :=
      edgeAct_edgeAct ((Edge.CompStruct.compId e).map (proj C)) b
    by_cases hb₀ : edgeAct ((proj C).app _ e.edge) b = y₀
    · -- At `y₀`, compare with the projections to the component.
      refine isEquivalence_component_left T' (a := 1) hb ?_ (h₅ hπe 1) (hρe 1)
      have hv (c : ℕ) {y : (tuple C) _⦋0⦌} (q : (tuple C).Edge (square.vertex s 0 0) y) :
          IsValid (finPointedOp.δ 0 ((proj C).app _ e.edge))
            (edgeAct ((proj C).app _ q.edge) c) := by
        rw [← δ_naturality_apply, e.tgt_eq]
        exact isValid_iff.2 (edgeAct_id_edgeAct (q.map (proj C)) c)
      refine eq_of_edgeAct_eq heE.1 (hv _ _) (hv _ _) ?_
      rw [hid, hb₀, ← hfw, ← hρ]
      exact edgeAct_edgeAct (T'.map (proj C)) 1
    · -- Away from `y₀`, compare with `f`.
      obtain ⟨a, ha⟩ := exists_edgeAct_eq
        ((Edge.isEquivalence_mk'_edge_iff (p.map (proj C))).1 h₃.1) b
      have ha' : edgeAct ((proj C).app _ p.edge) a =
          edgeAct ((proj C).app _ (Edge.id (square.vertex s 0 0)).edge) b := by
        refine ha.trans (congrArg (edgeAct · b) ?_)
        rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply]
      have hfa : edgeAct ((proj C).app _ f.edge) a = edgeAct ((proj C).app _ e.edge) b := by
        rw [← hid, ← ha']
        exact (edgeAct_edgeAct (T.map (proj C)) a).symm
      refine isEquivalence_component_left T hb ha' (fun h' ↦ h₄ a h' fun v hv ↦ hb₀ ?_)
        fun h' ↦ h a h' ?_
      · have hfv : edgeAct ((proj C).app _ f.edge) (edgeAct ((proj C).app _ π.edge) v) =
            edgeAct ((proj C).app _ e.edge) b := by
          rw [hv, ← hfa, ← Edge.id_edge]
          exact edgeAct_edgeAct (.compId (f.map (proj C))) a
        have hv' : edgeAct ((proj C).app _ π.edge) (edgeAct (Edge.id ((proj C).app _ z₀)).edge v) =
            edgeAct ((proj C).app _ π.edge) v := edgeAct_edgeAct (.compId (π.map (proj C))) v
        have h1 : edgeAct (Edge.id ((proj C).app _ z₀)).edge v = 1 := by
          refine hz₀ _ (isValid_iff.2 (edgeAct_id_edgeAct (Edge.id _) v)) fun h0 ↦ hb ?_
          rw [← hfv, ← hv', h0, edgeAct_zero, edgeAct_zero]
        rw [← hfv, ← hv', h1, hπ, hfw]
      · rw [hfa, Finset.mem_insert, not_or]
        exact ⟨hb₀, hbS⟩

/-- **Induction on maps of tuples.** A property of the maps of tuples with components in a geometric
setup holds for all of them if it holds for the equivalences and for the maps whose target has at
most one component, and if it is stable under composition and base change. -/
theorem edges_induction (hE : IsGeometricSetup C E) {P : (tuple C) _⦋1⦌ → Prop}
    (equivalence : ∀ {x y : (tuple C) _⦋0⦌} (e : (tuple C).Edge x y), e.IsEquivalence → P e.edge)
    (comp : ∀ {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} {g : (tuple C).Edge y z}
      {h : (tuple C).Edge x z}, Edge.CompStruct f g h → f.edge ∈ edges E → g.edge ∈ edges E →
        P f.edge → P g.edge → P h.edge)
    (pullback : ∀ {s : Δ[1] ⊗ Δ[1] ⟶ tuple C}, IsPullbackSquare s →
      (square.edgeFst s 1).edge ∈ edges E → P (square.edgeFst s 1).edge →
        P (square.edgeFst s 0).edge)
    (single : ∀ {x z : (tuple C) _⦋0⦌} (f : (tuple C).Edge x z), f.edge ∈ edges E →
      (∀ a, IsValid ((proj C).app _ z) a → a ≠ 0 → a = 1) → P f.edge)
    {f : (tuple C) _⦋1⦌} (hf : f ∈ edges E) : P f := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ a, edgeAct ((proj C).app _ f) a ∈ S :=
    ⟨Finset.range _, fun a ↦ Finset.mem_range.2
      (FinPointed.Hom.act_lt (transition (n := op ⦋1⦌) ((proj C).app _ f) (Fin.zero_le 1)) a)⟩
  exact edges_induction_of_finset hE equivalence comp
    (fun hs h h₁ _ _ ↦ pullback hs h (single _ h h₁)) S (Edge.mk' f) hf
    fun a _ h ↦ (h (hS a)).elim

/-- **Induction on maps of tuples, by changing one component at a time.** A property of the maps of
tuples with components in a geometric setup holds for all of them if it holds for the equivalences
and for the maps with at most one component which is not an equivalence, and if it is stable under
composition. -/
theorem edges_induction_component (hE : IsGeometricSetup C E) {P : (tuple C) _⦋1⦌ → Prop}
    (equivalence : ∀ {x y : (tuple C) _⦋0⦌} (e : (tuple C).Edge x y), e.IsEquivalence → P e.edge)
    (comp : ∀ {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} {g : (tuple C).Edge y z}
      {h : (tuple C).Edge x z}, Edge.CompStruct f g h → f.edge ∈ edges E → g.edge ∈ edges E →
        P f.edge → P g.edge → P h.edge)
    (component : ∀ f ∈ edges E,
      (∃ w, ∀ a h, a ≠ w → (Edge.mk' (component f a h)).IsEquivalence) → P f)
    {f : (tuple C) _⦋1⦌} (hf : f ∈ edges E) : P f := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ a, edgeAct ((proj C).app _ f) a ∈ S :=
    ⟨Finset.range _, fun a ↦ Finset.mem_range.2
      (FinPointed.Hom.act_lt (transition (n := op ⦋1⦌) ((proj C).app _ f) (Fin.zero_le 1)) a)⟩
  exact edges_induction_of_finset hE equivalence comp (fun _ _ _ h h' ↦ component _ h h') S
    (Edge.mk' f) hf fun a _ h ↦ (h (hS a)).elim

/-- **The geometric setup on tuples**: if `E` is a geometric setup on a quasicategory `C`, the maps
of finite tuples of objects of `C` which lie over isomorphisms of finite pointed sets and whose
components lie in `E` form a geometric setup. -/
theorem isGeometricSetup_edges (hE : IsGeometricSetup C E) :
    IsGeometricSetup (tuple C) (edges E) := by
  refine .of_admitsBaseChange (fun _ ↦ mem_edges_of_isEquivalence hE.mem_of_isEquivalence)
    (edges_comp hE.mem_of_compStruct) (edges_cancel hE.mem_of_postcomp) fun f hf ↦ ?_
  have he {x y : (tuple C) _⦋0⦌} (e : (tuple C).Edge x y) (h : e.IsEquivalence) :
      e.edge ∈ edges E := mem_edges_of_isEquivalence hE.mem_of_isEquivalence h
  refine edges_induction hE (P := AdmitsBaseChange (edges E))
    (fun e h ↦ AdmitsBaseChange.of_isEquivalence he h)
    (fun t _ _ ↦ AdmitsBaseChange.comp (edges_comp hE.mem_of_compStruct) t)
    (fun hs _ ↦ AdmitsBaseChange.of_isPullbackSquare hs) (fun f₀ hf₀ hz g hg ↦ ?_) hf
  obtain ⟨s, h₁, h₂, h₃, hs, -⟩ := exists_isPullbackSquare_of_edge hE
    (Edge.mk g rfl (hg.trans f₀.tgt_eq)) f₀ hf₀ (eq_of_forall_eq_one hz _)
  exact ⟨s, h₁, h₂, h₃, hs⟩

end tuple

end SSet
