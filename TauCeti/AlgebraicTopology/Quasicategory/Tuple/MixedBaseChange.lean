/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.PullbackBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LocallyCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MixedDetection
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackReflection
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.FiniteLimits
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Single
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Square
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Right adjoints for functors on correspondences of tuples

Let `I` and `P` be geometric setups on a quasicategory `C` with finite limits, and let `q` be a
coCartesian fibration over the correspondences of tuples of objects of `C` with second leg in `I`.
Its restriction to the reversed maps of tuples describes the pullback functors, and `q` describes
the functors `j_!` for `j` in `I` as well. Suppose that the pullback functors along the edges in `P`
have right adjoints which satisfy base change and the projection formula, and which commute with the
functors `j_!` for `j` in `I`. We show that the same holds for the maps of tuples with components in
`P` and in `I` (`SSet.tuple.hasProperPushforward`).

## References

* C. Heyer and L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet

/-- Two squares in a strict Segal simplicial set agree if their edges do. -/
lemma square.ext_of_isStrictSegal {X : SSet.{u}} [X.IsStrictSegal] {σ τ : Δ[1] ⊗ Δ[1] ⟶ X}
    (h₁ : ∀ i, (square.edgeFst σ i).edge = (square.edgeFst τ i).edge)
    (h₂ : ∀ i, (square.edgeSnd σ i).edge = (square.edgeSnd τ i).edge) : σ = τ := by
  refine SSet.prodStdSimplex₁.square_hom_ext (yonedaEquiv.injective ?_) (yonedaEquiv.injective ?_)
  · refine IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0) ?_ ?_
    · exact (square.edgeFst_one_edge_eq_δ σ).symm.trans ((h₁ 1).trans
        (square.edgeFst_one_edge_eq_δ τ))
    · exact (square.edgeSnd_zero_edge_eq_δ σ).symm.trans ((h₂ 0).trans
        (square.edgeSnd_zero_edge_eq_δ τ))
  · refine IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0) ?_ ?_
    · exact (square.edgeSnd_one_edge_eq_δ σ).symm.trans ((h₂ 1).trans
        (square.edgeSnd_one_edge_eq_δ τ))
    · exact (square.edgeFst_zero_edge_eq_δ σ).symm.trans ((h₁ 0).trans
        (square.edgeFst_zero_edge_eq_δ τ))

namespace tuple

open finPointedOp

variable {C : SSet.{u}} [Quasicategory C] {I P : Set (C _⦋1⦌)}

omit [Quasicategory C] in
private lemma proj_app_single_app_one (e : C _⦋1⦌) : (proj C).app _ ((single C).app _ e) =
    finPointedOp.σ 0 (ComposableArrows.mk₀ (op (FinPointed.mk 1))) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    show single C ≫ proj C = _ from diagonalAt_proj _]
  rfl

omit [Quasicategory C] in
private lemma edgeAct_single_app_ne_zero (e : C _⦋1⦌) :
    edgeAct ((proj C).app _ ((single C).app _ e)) 1 ≠ 0 := by
  rw [proj_app_single_app_one]
  exact one_ne_zero

omit [Quasicategory C] in
/-- A tuple of length one of edges is admissible if and only if the edge is. -/
lemma single_app_mem_edges_iff {e : C _⦋1⦌} : (single C).app _ e ∈ edges I ↔ e ∈ I :=
  ⟨fun h ↦ Set.mem_of_eq_of_mem (component_diagonalAt_app _ e 1 _).symm
    (h.2 1 (edgeAct_single_app_ne_zero e)), fun h ↦ (isGeometricSetupHom_single I).mapsTo h⟩

instance reflectsIsomorphisms_mapHomotopyCategory_single :
    (mapHomotopyCategory (single C)).ReflectsIsomorphisms := by
  refine (reflectsIsomorphisms_mapHomotopyCategory_iff _).2 fun {x y} e he ↦ ?_
  have h : edgeAct ((proj C).app _ (e.map (single C)).edge) 1 ≠ 0 := by
    rw [Edge.map_edge]
    exact edgeAct_single_app_ne_zero _
  have := isEquivalence_component he 1 h
  exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
    ((component_congr (Edge.map_edge _ _) rfl h).trans (component_diagonalAt_app _ _ 1 _))).1 this

/-- A square of tuples of length one is a pullback square if and only if it is one in `C`. -/
theorem isPullbackSquare_of_comp_single (hC : IsGeometricSetup C Set.univ)
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare (σ ≫ single C)) : IsPullbackSquare σ := by
  obtain ⟨ρ, h₁, h₂, hρ⟩ := hC.exists_isPullbackSquare_of_mem
    ((square.edgeSnd σ 1).ofEq rfl rfl) (square.edgeFst σ 1) (Set.mem_univ _)
  exact hρ.of_comp (single C) h₂.symm h₁.symm
    ((isGeometricSetupHom_single Set.univ).isPullbackSquare hρ (Set.mem_univ _)) hσ

omit [Quasicategory C] in
/-- A square of tuples with admissible edges in the first direction lies in `C` if the edges of its
cospan do. -/
theorem exists_comp_single_eq_of_edges {σ : Δ[1] ⊗ Δ[1] ⟶ tuple C}
    (hσ : (square.edgeFst σ 0).edge ∈ edges I) {f g : C _⦋1⦌}
    (hf : (square.edgeFst σ 1).edge = (single C).app _ f)
    (hg : (square.edgeSnd σ 1).edge = (single C).app _ g) :
    ∃ σ' : Δ[1] ⊗ Δ[1] ⟶ C, σ' ≫ single C = σ := by
  let p : finPointedOp.{u} _⦋0⦌ := ComposableArrows.mk₀ (op (FinPointed.mk 1))
  have hp (e : C _⦋1⦌) : (proj C).app _ ((single C).app _ e) = finPointedOp.σ 0 p :=
    proj_app_single_app_one e
  have hc (i : Fin 2) : (square.edgeFst (const p : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _) i).edge =
      finPointedOp.σ 0 p := by
    rw [square.edgeFst_edge, comp_const, σ_zero_eq_yonedaEquiv_const]
  have hc' (i : Fin 2) : (square.edgeSnd (const p : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _) i).edge =
      finPointedOp.σ 0 p := by
    rw [square.edgeSnd_edge, comp_const, σ_zero_eq_yonedaEquiv_const]
  have hF (i : Fin 2) : (square.edgeFst (σ ≫ proj C) i).edge = finPointedOp.σ 0 p := by
    rw [square.edgeFst_comp_edge]
    fin_cases i
    · obtain ⟨f', -, hf'⟩ := exists_single_app_eq_of_mem_edges hσ (by
        rw [(square.edgeFst σ 0).tgt_eq, ← (square.edgeSnd σ 1).src_eq, hg, δ_naturality_apply, hp]
        rfl)
      exact (congrArg _ hf').trans (hp f')
    · exact (congrArg _ hf).trans (hp f)
  have hS : (square.edgeSnd (σ ≫ proj C) 1).edge = finPointedOp.σ 0 p := by
    rw [square.edgeSnd_comp_edge, hg, hp]
  refine exists_comp_single_eq σ (square.ext_of_isStrictSegal (fun i ↦ (hF i).trans (hc i).symm)
    fun i ↦ .trans ?_ (hc' i).symm)
  fin_cases i
  · obtain ⟨d, ⟨c₁⟩, ⟨c₂⟩⟩ := square.exists_compStruct_diagonal (σ ≫ proj C)
    have hid {y z : finPointedOp.{u} _⦋0⦌} {b : Edge y z} (hb : b.edge = finPointedOp.σ 0 p) :
        b.edge = (Edge.id y).edge := by
      have h₀ : y = p := by rw [← b.src_eq, hb]; exact δ_comp_σ_succ_apply (0 : Fin 1) p
      rw [hb, Edge.id_edge, h₀]
    have h₁ : d.edge = finPointedOp.σ 0 p :=
      (c₁.edge_eq_of_isStrictSegal (Edge.CompStruct.compId _) rfl (hid hS)).trans (hF 0)
    exact ((c₂.edge_eq_of_isStrictSegal (Edge.CompStruct.compId _) rfl (hid (hF 1))).symm).trans h₁
  · exact hS

omit [Quasicategory C] in
lemma edgeFst_comp_single_mem_edges {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : (square.edgeFst σ 1).edge ∈ I) :
    (square.edgeFst (σ ≫ single C) 1).edge ∈ edges I := by
  rw [square.edgeFst_comp_edge]
  exact (isGeometricSetupHom_single I).mapsTo h

variable {U Y : SSet.{u}} (hI : IsGeometricSetup C I) {q : U ⟶ corr (tuple C) (edges I)}
  [CoCartesianFibration q] {t : Y ⟶ U} {q' : Y ⟶ (tuple C).op} [CoCartesianFibration q']
  (sq : IsPullback t q' q (corr.contravariant (isGeometricSetup_edges hI)))

include sq in
/-- **Right adjoints on tuples.** Let `q` be a coCartesian fibration over the correspondences of
tuples with second leg in `I`. Suppose that the pullback functors along the edges of `C` in `P` have
right adjoints which satisfy base change and the projection formula, and which commute with `j_!`
for the edges `j` of `C` in `I`. Then the pullback functors along the maps of tuples with components
in `P` have right adjoints which satisfy base change and commute with `j_!` for the maps of tuples
`j` with components in `I`. -/
theorem hasProperPushforward (hC : IsGeometricSetup C Set.univ) (ht : ∃ x, C.IsTerminalVertex x)
    (hP : IsGeometricSetup C P) (H : SatisfiesProjectionFormula q' P)
    (hcomm : ∀ {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
      (h : (square.edgeFst σ 1).edge ∈ I), (square.edgeSnd σ 1).edge ∈ P →
        PushforwardPreservesCartesian q (corr.mixedSquare (isGeometricSetup_edges hI)
          ((isGeometricSetupHom_single I).isPullbackSquare hσ h)
          (edgeFst_comp_single_mem_edges h))) :
    HasProperPushforward (isGeometricSetup_edges hI) q (edges P) := by
  have hT := tuple.isGeometricSetup_univ hC ht
  have hI' := isGeometricSetup_edges hI
  have hP' := isGeometricSetup_edges hP
  have := corr.quasicategory hI'
  have hbase {σ : Δ[1] ⊗ Δ[1] ⟶ tuple C} (hσ : IsPullbackSquare σ)
      (h : (square.edgeSnd σ 1).edge ∈ edges P) :
      PushforwardPreservesCartesian q (corr.contravariantSquare hI' σ) := by
    rw [corr.contravariantSquare_eq, pushforwardPreservesCartesian_comp_iff sq]
    exact (H.satisfiesPullbackBaseChange hP h (by
      rw [(square.edgeSnd σ 1).tgt_eq, (square.edgeFst σ 1).tgt_eq]))
      |>.pushforwardPreservesCartesian_opSquare hσ rfl rfl
  refine ⟨fun {c d} e he y hy ↦ ?_, hbase, fun {σ} hσ h h' ↦ ?_⟩
  · let l := sq.lift (yonedaEquiv.symm y) (yonedaEquiv.symm d) (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hy])
    have hl : t.app _ (yonedaEquiv l) = y := by
      rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
    have hl' : q'.app _ (yonedaEquiv l) = d := by
      rw [← yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
    obtain ⟨x, f, hf, hfe⟩ := hasCartesianLifts_iff.1 (H.hasCartesianLifts_edges hP he)
      (yonedaEquiv l) (hl'.trans e.tgt_eq.symm)
    refine ⟨t.app _ x, (f.map t).ofEq rfl hl, ?_,
      ((Edge.isCartesian_map_iff_of_isPullback sq f).2 hf).of_edge_eq (Edge.ofEq_edge ..).symm⟩
    refine (congrArg _ (Edge.ofEq_edge (f.map t) rfl hl)).trans ?_
    rw [Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.w,
      NatTrans.comp_app_apply, hfe]
    rfl
  obtain ⟨k, ⟨e⟩⟩ := exists_entries (square.vertex σ 1 1)
  obtain ⟨e', π, s, g, hs⟩ := e.exists_isPullbackSquare hP (square.edgeSnd σ 1) h'
  refine corr.pushforwardPreservesCartesian_mixedSquare hT hI' hσ h
    (ρ := fun k ↦ (β_ _ _).hom ≫ s k)
    (fun k ↦ (square.isPullbackSquare_flip_iff _).2 (hs k).1)
    (fun k ↦ (square.edgeSnd_flip_edge _ _).trans (hs k).2.2.1) (fun j ↦ ?_)
    (fun τ hτ hτ' ↦ hbase hτ ?_) (fun k τ hτ hτI hτ₁ hb ↦ ?_)
  · simp only [square.edgeFst_flip_edge]
    revert j
    rw [Fin.forall_fin_two]
    constructor
    · simp only [(hs _).2.2.2.1]
      exact ((H.isSegalTuple e').reindex π).map_of_isPullback sq
    · simp only [(hs _).2.1]
      exact (H.isSegalTuple e).map_of_isPullback sq
  · rw [hτ']
    exact hP'.toIsBaseChangeStable.edgeSnd_mem_of_isPullbackSquare hσ h'
  · rw [square.edgeSnd_flip_edge, (hs k).2.2.2.2.2] at hτ₁
    obtain ⟨f, -, hf'⟩ := exists_single_app_eq_of_mem_edges hτI (by
      rw [(square.edgeFst τ 1).tgt_eq, ← (square.edgeSnd τ 1).tgt_eq, hτ₁, δ_naturality_apply,
        proj_app_single_app_one]
      rfl)
    obtain ⟨σ', rfl⟩ := exists_comp_single_eq_of_edges (hI'.mem_of_isPullbackSquare hτ hτI) hf' hτ₁
    rw [square.edgeSnd_comp_edge] at hτ₁
    have hf₁ : (square.edgeFst σ' 1).edge ∈ I :=
      single_app_mem_edges_iff.1 (by rwa [← square.edgeFst_comp_edge])
    exact hcomm (isPullbackSquare_of_comp_single hC hτ) hf₁
      (single_app_mem_edges_iff.1 (hτ₁ ▸ (isGeometricSetupHom_single P).mapsTo (hs k).2.2.2.2.1))

end tuple

end SSet
