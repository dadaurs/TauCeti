/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.BaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Single

/-!
# Base change on tuples from base change and the projection formula

Let `q : Y ⟶ (tuple C)ᵒᵖ` be a coCartesian fibration which satisfies the Segal condition: the fibre
over a tuple is the product of the fibres over its entries (`SSet.tuple.IsSegalTuple`). We think of
`q` as a functor `D` on `C` with a tensor product. Let `K` be a class of edges of `C` in a geometric
setup, and assume that (`SSet.tuple.SatisfiesProjectionFormula`)

* the pullback `f^*` has a right adjoint `f_*` for `f ∈ K`;
* `f_*` satisfies base change along all edges of `C`;
* `f_*` satisfies base change along `(c) ⟶ (c, c)` for the map of tuples
  `(f, id) : (u, c) ⟶ (c, c)`; this is the projection formula for `f_*`.

Then pullback along every map of tuples with components in `K` has a right adjoint, which satisfies
base change along all maps of tuples
(`SSet.tuple.SatisfiesProjectionFormula.hasCartesianLifts_edges`,
`SSet.tuple.SatisfiesProjectionFormula.satisfiesPullbackBaseChange`).

By induction one can assume that at most one component of `f` is not an equivalence. By the Segal
condition, it suffices to consider maps `g : (c) ⟶ W`. Such a map factors through a map
`(c, c) ⟶ W` for which only the first component of the base change `f'` of `f` is not an
equivalence, and base change for `f'` along `(c) ⟶ (c, c)` is the projection formula.

## References

* C. Heyer and L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet.tuple

open finPointedOp

variable {C Y : SSet.{u}} [Quasicategory C] {K : Set (C _⦋1⦌)}

/-- The Segal condition for a fibration over the opposite of the category of tuples: the fibre over
a tuple is the product of the fibres over its entries. -/
@[expose] def IsSegalTuple (q : Y ⟶ (tuple C).op) [InnerFibration q] : Prop :=
  ∀ ⦃n : FinPointed.{u}⦄ ⦃a : (tuple C) _⦋0⦌⦄ (e : Entries n a),
    IsSegalFamily q (opObjEquiv.symm a) fun i ↦ opObjEquiv.symm (e.edge i).edge

/-- Pullback along the edges in `K` has a right adjoint which satisfies base change and the
projection formula. -/
structure SatisfiesProjectionFormula (q : Y ⟶ (tuple C).op) [CoCartesianFibration q]
    (K : Set (C _⦋1⦌)) : Prop where
  /-- The Segal condition. -/
  isSegalTuple : IsSegalTuple q
  /-- Pullback along `f ∈ K` has a right adjoint. -/
  hasCartesianLifts : ∀ f ∈ K, HasCartesianLifts q (opObjEquiv.symm ((single C).app _ f))
  /-- The right adjoint of pullback along `f ∈ K` satisfies base change. -/
  baseChange : ∀ f ∈ K, ∀ g, C.δ 0 f = C.δ 0 g →
    SatisfiesPullbackBaseChange q ((single C).app _ f) ((single C).app _ g)
  /-- The right adjoint of pullback along `f ∈ K` satisfies the projection formula. -/
  projectionFormula : ∀ ⦃u c : C _⦋0⦌⦄ (f : C.Edge u c), f.edge ∈ K →
    SatisfiesPullbackBaseChange q (pairEdge f).edge (constantEdge c (FinPointed.fold (.mk 2))).edge

omit [Quasicategory C] in
/-- An object is determined by the tuple of length one it defines. -/
lemma single_app_zero_injective : Function.Injective ((single C).app (op ⦋0⦌)) := fun x y h ↦ by
  have key : (single C).app _ (C.σ 0 x) = (single C).app _ (C.σ 0 y) := by
    rw [σ_naturality_apply, σ_naturality_apply, h]
  have hx : edgeAct ((proj C).app _ ((single C).app _ (C.σ 0 x))) 1 ≠ 0 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      show single C ≫ proj C = _ from diagonalAt_proj _]
    exact one_ne_zero
  have := (component_diagonalAt_app _ _ 1 hx).symm.trans
    ((component_congr key rfl hx).trans (component_diagonalAt_app _ _ 1 _))
  rw [← δ_comp_σ_self_apply (0 : Fin 1) x, ← δ_comp_σ_self_apply (0 : Fin 1) y]
  exact congrArg _ this

omit [Quasicategory C] in
/-- A tuple of length one is given by an object. -/
lemma exists_single_app_zero_eq {x : (tuple C) _⦋0⦌}
    (hx : (proj C).app _ x = nerveEquiv.symm (op (.mk 1))) : ∃ c, (single C).app _ c = x := by
  obtain ⟨e, he⟩ := exists_single_app_eq (t := (tuple C).σ 0 x) (by
    rw [σ_naturality_apply, hx]
    rfl)
  refine ⟨C.δ 0 e, ?_⟩
  rw [δ_naturality_apply, he]
  exact δ_comp_σ_self_apply (0 : Fin 1) x

omit [Quasicategory C] in
lemma pairEdge_mem_edges (hK : IsGeometricSetup C K) {u c : C _⦋0⦌} {e : C.Edge u c}
    (he : e.edge ∈ K) : (pairEdge e).edge ∈ edges K :=
  Labels.edge_homOfLE_mem_edges _ (graph.diagram_app_mem e hK he) _

namespace SatisfiesProjectionFormula

variable {q : Y ⟶ (tuple C).op} [CoCartesianFibration q] {V W b : (tuple C) _⦋0⦌}
  {n k : FinPointed.{u}} {c : C _⦋0⦌}

private lemma exists_squares (h : IsSegalTuple q) (hK : IsGeometricSetup C K) (e : Entries k W)
    (f : (tuple C).Edge b W) (hf : f.edge ∈ edges K) :
    ∃ (s : Fin k.len → (Δ[1] ⊗ Δ[1] ⟶ tuple C)) (g : Fin k.len → C _⦋1⦌),
      (∀ i, IsPullbackSquare (s i) ∧ (square.edgeSnd (s i) 1).edge = (e.edge i).edge ∧
        (square.edgeFst (s i) 1).edge = f.edge ∧ g i ∈ K ∧
          (square.edgeFst (s i) 0).edge = (single C).app _ (g i)) ∧
      IsSegalFamily q (opObjEquiv.symm ((tuple C).δ 1 f.edge))
        (fun i ↦ opObjEquiv.symm (square.edgeSnd (s i) 0).edge) ∧
      IsSegalFamily q (opObjEquiv.symm ((tuple C).δ 0 f.edge))
        (fun i ↦ opObjEquiv.symm (square.edgeSnd (s i) 1).edge) := by
  obtain ⟨e', σ, s, g, hs⟩ := e.exists_isPullbackSquare hK f hf
  refine ⟨s, g, fun i ↦ ⟨(hs i).1, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2.2⟩, ?_, ?_⟩
  · simp only [(hs _).2.2.2.1, f.src_eq]
    exact (h e').reindex σ
  · simp only [(hs _).2.1, f.tgt_eq]
    exact h e

variable (H : SatisfiesProjectionFormula q K) (hK : IsGeometricSetup C K)
include H hK

/-- Pullback along a map of tuples with components in `K` has a right adjoint. -/
theorem hasCartesianLifts_edges {f : (tuple C) _⦋1⦌} (hf : f ∈ edges K) :
    HasCartesianLifts q (opObjEquiv.symm f) := by
  obtain ⟨k, ⟨e⟩⟩ := exists_entries ((tuple C).δ 0 f)
  obtain ⟨s, g, hs, h₀, h₁⟩ := exists_squares H.isSegalTuple hK e (Edge.mk' f) hf
  exact hasCartesianLifts_of_isSegalFamily (fun i ↦ (hs i).2.2.1) h₀ h₁ fun i ↦ by
    rw [(hs i).2.2.2.2]
    exact H.hasCartesianLifts _ (hs i).2.2.2.1

/-- The right adjoint of pullback along a map of tuples with components in `K` satisfies base
change along the entries. -/
theorem baseChange_entry (e : Entries k W) (f : (tuple C).Edge b W) (hf : f.edge ∈ edges K)
    (i : Fin k.len) : SatisfiesPullbackBaseChange q f.edge (e.edge i).edge := by
  obtain ⟨s, g, hs, h₀, h₁⟩ := exists_squares H.isSegalTuple hK e f hf
  rw [← (hs i).2.1]
  exact satisfiesPullbackBaseChange_of_isSegalFamily (fun i ↦ (hs i).2.2.1) h₀ h₁ (fun i ↦ by
    rw [(hs i).2.2.2.2]
    exact H.hasCartesianLifts _ (hs i).2.2.2.1) (hs i).1

/-- Base change along `g` can be checked on the entries of its source. -/
theorem baseChange_of_entries (e : Entries n V) (f : (tuple C).Edge b W) (hf : f.edge ∈ edges K)
    (g : (tuple C).Edge V W) (h : ∀ (i : Fin n.len) (g' : (tuple C).Edge (e.entry i) W),
      Nonempty (Edge.CompStruct (e.edge i) g g') → SatisfiesPullbackBaseChange q f.edge g'.edge) :
    SatisfiesPullbackBaseChange q f.edge g.edge := by
  have hT := isGeometricSetup_edges hK
  obtain ⟨τ, h₁, h₂, hτ⟩ := hT.exists_isPullbackSquare_of_mem g f hf
  have hv : square.vertex τ 1 0 = V := by rw [← (square.edgeSnd τ 1).src_eq, h₁, g.src_eq]
  obtain ⟨s, t, hs, h₀, h₁'⟩ := exists_squares H.isSegalTuple hK e
    ((square.edgeFst τ 0).ofEq rfl hv) (hT.mem_of_isPullbackSquare hτ (h₂ ▸ hf))
  rw [← h₁, ← h₂]
  refine SatisfiesPullbackBaseChange.of_isSegalFamily h₀ h₁' hτ rfl (fun i ↦ (hs i).2.2.1)
    (fun i ↦ (hs i).1) fun i x y z g₁ g₂ g' e₁ e₂ c ↦ ?_
  rw [(hs i).2.1] at e₁
  rw [h₁] at e₂
  obtain rfl : x = _ := by rw [← g₁.src_eq, e₁, (e.edge i).src_eq]
  obtain rfl : y = _ := by rw [← g₁.tgt_eq, e₁, (e.edge i).tgt_eq]
  obtain rfl : z = _ := by rw [← g₂.tgt_eq, e₂, g.tgt_eq]
  obtain rfl := Edge.ext e₁
  obtain rfl := Edge.ext e₂
  rw [h₂]
  exact h i g' ⟨c⟩

/-- Base change is stable under composition of maps of tuples with components in `K`. -/
theorem baseChange_comp {x y z w : (tuple C) _⦋0⦌} {f₁ : (tuple C).Edge x y}
    {f₂ : (tuple C).Edge y z} {f : (tuple C).Edge x z} (c : Edge.CompStruct f₁ f₂ f)
    (hf₁ : f₁.edge ∈ edges K) (hf₂ : f₂.edge ∈ edges K) (g : (tuple C).Edge w z)
    (h₁ : ∀ (w' : (tuple C) _⦋0⦌) (g' : (tuple C).Edge w' y),
      SatisfiesPullbackBaseChange q f₁.edge g'.edge)
    (h₂ : SatisfiesPullbackBaseChange q f₂.edge g.edge) :
    SatisfiesPullbackBaseChange q f.edge g.edge := by
  have hT := isGeometricSetup_edges hK
  obtain ⟨σ, e₁, e₂, hσ⟩ := hT.exists_isPullbackSquare_of_mem g f₂ hf₂
  let g' := (square.edgeSnd σ 0).ofEq (y₁ := y) rfl
    (by rw [← (square.edgeFst σ 1).src_eq, e₂, f₂.src_eq])
  obtain ⟨τ, e₁', e₂', hτ⟩ := hT.exists_isPullbackSquare_of_mem g' f₁ hf₁
  rw [← e₁]
  exact .comp_left c hσ hτ e₂ e₂' e₁' (by rwa [e₁]) (h₁ _ g') (H.hasCartesianLifts_edges hK hf₂)
    (H.hasCartesianLifts_edges hK hf₁)

variable (f : (tuple C).Edge b W) (hf : f.edge ∈ edges K)
  (g : (tuple C).Edge ((single C).app _ c) W)
include hf

/-- Base change along a map out of a tuple of length one which factors through the empty tuple. -/
theorem baseChange_of_act_eq_zero {α : k ⟶ .mk 1} (hα : ∀ a, α.act a = 0)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk α.op).edge) :
    SatisfiesPullbackBaseChange q f.edge g.edge := by
  obtain ⟨β, h, _, f₂, ⟨c'⟩, hf₂, h₂, _, h'⟩ := exists_split_of_act_eq_zero hK hf hα hg
  exact .comp_right c' h₂ h'
    (H.baseChange_of_entries hK (constantEntries c _) f hf h fun i ↦ i.elim0)
    (.of_isEquivalence ((Edge.isEquivalence_mk'_edge_iff _).2 hf₂) _)

/-- Base change along a map out of a tuple of length one over an inert projection. -/
theorem baseChange_ρ (e : Entries k W) (i : Fin k.len)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk (FinPointed.ρ i).op).edge) :
    SatisfiesPullbackBaseChange q f.edge g.edge := by
  obtain ⟨t, g', ht, ⟨c⟩⟩ := e.exists_factor i g hg
  obtain ⟨s, u, hs, -⟩ := exists_squares H.isSegalTuple hK e f hf
  obtain ⟨hs, h₁, h₂, hu, h₃⟩ := hs i
  have hb := hs.isBaseChange
  rw [h₁, h₂, h₃] at hb
  have hu' : (tuple C).δ 0 ((single C).app _ (u i)) = e.entry i := by
    rw [← h₃, (square.edgeFst (s i) 0).tgt_eq, ← (square.edgeSnd (s i) 1).src_eq, h₁,
      (e.edge i).src_eq]
  obtain ⟨_, f'', -, hb'⟩ := (isGeometricSetup_edges hK).exists_isBaseChange
    ((Edge.mk' ((single C).app _ (u i))).ofEq rfl hu') g' ((isGeometricSetupHom_single K).mapsTo hu)
  refine .comp_right c hb hb' (H.baseChange_entry hK e f hf i) ?_
  rw [ht]
  refine H.baseChange _ hu _ (single_app_zero_injective ?_)
  rw [δ_naturality_apply, δ_naturality_apply, hu', ← ht, g'.tgt_eq]

/-- Base change along a map `h : (c, …, c) ⟶ W` which is the restriction of `α : ⟨k⟩ ⟶ ⟨1⟩`. -/
theorem baseChange_restrict (e : Entries k W) {α : k ⟶ .mk 1}
    {h : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op k))).app _ c) W}
    (hh : (proj C).app _ h.edge = (nerve.edgeMk (restrict α).op).edge) :
    SatisfiesPullbackBaseChange q f.edge h.edge := by
  refine H.baseChange_of_entries hK (constantEntries c k) f hf h fun i g ⟨c'⟩ ↦ ?_
  have hg := proj_app_edge_of_compStruct c' ((constantEntries c k).proj_app_edge i) hh
  obtain ⟨hi, hi'⟩ | hi := restrict_ρ α i
  · rw [hi'] at hg
    exact H.baseChange_ρ hK f hf g e i hg
  · exact H.baseChange_of_act_eq_zero hK f hf g hi hg

/-- Base change along a map `g : (c) ⟶ W` over `α` if the components of `f` at the elements at which
`α` does not vanish are equivalences. -/
theorem baseChange_of_component (e : Entries k W) {α : k ⟶ .mk 1}
    (hα : ∀ a h, α.act a ≠ 0 → (Edge.mk' (component f.edge a h)).IsEquivalence)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk α.op).edge) :
    SatisfiesPullbackBaseChange q f.edge g.edge := by
  obtain ⟨h, _, f₂, hh, ⟨c'⟩, hf₂, h₂, _, h'⟩ := exists_split hK f hf (FinPointed.fold k)
    (act_fold_ne_zero k) (restrict α) g (by rw [hg, restrict_fold])
  exact .comp_right c' h₂ h' (H.baseChange_restrict hK f hf e hh)
    (.of_isEquivalence ((Edge.isEquivalence_mk'_edge_iff _).2
      (isEquivalence_of_isBaseChange_restrict hK e hf hα hh hf₂ h₂)) _)

/-- **Base change from the projection formula.** Base change along a map `g : (c) ⟶ W` for a map of
tuples `f` with at most one component which is not an equivalence. -/
theorem baseChange_of_forall_ne (e : Entries k W) {w : ℕ}
    (hw : ∀ a h, a ≠ w → (Edge.mk' (component f.edge a h)).IsEquivalence) :
    SatisfiesPullbackBaseChange q f.edge g.edge := by
  obtain ⟨α, hg⟩ := exists_proj_app_edge_eq g (m := .mk 1) (n := k)
    ((congrArg ((proj C).app _) (diagonalAt_app_zero _ c)).trans
      (proj_app_diagonal_app (n := op ⦋0⦌) _)) e.proj_app
  obtain ⟨h, d, f₂, hh, ⟨c'⟩, hf₂, h₂, _, h'⟩ := exists_split hK f hf (FinPointed.fold (.mk 2))
    (act_fold_ne_zero _) (separate α w) g (by rw [hg, separate_fold])
  refine .comp_right c' h₂ h' ?_ ?_
  · refine H.baseChange_of_entries hK (constantEntries c _) f hf h fun i g ⟨c'⟩ ↦ ?_
    have hg := proj_app_edge_of_compStruct c' ((constantEntries c _).proj_app_edge i) hh
    obtain rfl | rfl := (by decide +revert : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    · obtain ⟨i, hi⟩ | hi := separate_ρ_zero α w
      · rw [hi] at hg
        exact H.baseChange_ρ hK f hf g e i hg
      · exact H.baseChange_of_act_eq_zero hK f hf g hi hg
    · exact H.baseChange_of_component hK f hf g e
        (fun a h ha ↦ hw a h (separate_ρ_one α w ha)) hg
  · obtain ⟨g₂, ⟨c₂⟩⟩ := (constantEdge c (FinPointed.ρ (n := .mk 2) 1)).exists_compStruct h
    have hg₂ := proj_app_edge_of_compStruct c₂ ((constantEntries c _).proj_app_edge _) hh
    obtain ⟨_, f₃, -, h₃⟩ := (isGeometricSetup_edges hK).exists_isBaseChange f₂
      (constantEdge c (FinPointed.ρ (n := .mk 2) 1)) hf₂
    have := isEquivalence_of_isBaseChange_of_component hK e hf
      (fun a h ha ↦ hw a h (separate_ρ_one α w ha)) hg₂ (h₂.comp c₂ h₃)
    obtain ⟨u, ε, y, z, r, p, f₂', hε, hr, hp, hf₂', ⟨c₃⟩⟩ := exists_compStruct_pairEdge f₂ hf₂
      (((constantEntries c (.mk 2)).isEquivalence_iff_of_isBaseChange hK 1 f₂ hf₂ h₃).1 this)
    rw [← hf₂']
    refine H.baseChange_comp hK c₃ (mem_edges_of_isEquivalence hK.mem_of_isEquivalence hr)
      (hp ▸ pairEdge_mem_edges hK hε)
      ((constantEdge c (FinPointed.fold (.mk 2))).ofEq rfl ?_)
      (fun _ _ ↦ .of_isEquivalence ((Edge.isEquivalence_mk'_edge_iff _).2 hr) _) ?_
    · rw [← f₂'.tgt_eq, hf₂', f₂.tgt_eq]
    · rw [hp]
      exact H.projectionFormula ε hε

omit f hf g in
/-- **Base change on tuples.** The right adjoint of pullback along a map of tuples with components
in `K` satisfies base change along all maps of tuples. -/
theorem satisfiesPullbackBaseChange {f g : (tuple C) _⦋1⦌} (hf : f ∈ edges K)
    (hfg : (tuple C).δ 0 f = (tuple C).δ 0 g) : SatisfiesPullbackBaseChange q f g := by
  refine edges_induction_component hK (P := fun f ↦ ∀ ⦃V W⦄ (g : (tuple C).Edge V W),
    (tuple C).δ 0 f = W → SatisfiesPullbackBaseChange q f g.edge) (fun e he _ _ g _ ↦
      .of_isEquivalence ((Edge.isEquivalence_mk'_edge_iff _).2 he) _) ?_ ?_ hf (Edge.mk' g) hfg
  · rintro x y z f₁ f₂ f c hf₁ hf₂ h₁ h₂ V W g rfl
    exact H.baseChange_comp hK c hf₁ hf₂ (g.ofEq rfl f.tgt_eq) (fun _ g' ↦ h₁ g' f₁.tgt_eq)
      (h₂ g (f₂.tgt_eq.trans f.tgt_eq.symm))
  · rintro f hf ⟨w, hw⟩ V W g rfl
    obtain ⟨n, ⟨e⟩⟩ := exists_entries V
    obtain ⟨k, ⟨e'⟩⟩ := exists_entries ((tuple C).δ 0 f)
    refine H.baseChange_of_entries hK e (Edge.mk' f) hf g fun i g' _ ↦ ?_
    obtain ⟨c, hc⟩ := exists_single_app_zero_eq (e.proj_app_entry i)
    exact H.baseChange_of_forall_ne hK (Edge.mk' f) hf (g'.ofEq hc.symm rfl) e' hw

end SatisfiesProjectionFormula

end SSet.tuple
