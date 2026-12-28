/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Correspondence
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesianLift
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic

/-!
# coCartesian lifts of inert maps to correspondences of tuples

Let `(C, E)` be a geometric setup. The projection `Corr(C, E)^⊗ ⟶ N(Fin_*)` admits coCartesian
lifts of the inert maps (`SSet.corrOperad.hasInertCoCartesianLifts_proj`). A lift of an inert map
`α : ⟨n⟩ ⟶ ⟨m⟩` starting at `(xᵢ)` is the span `(xᵢ) ⟵ (x_{α⁻¹(j)}) ⟶ (x_{α⁻¹(j)})` whose legs
have identities as components.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet

namespace finPointedOp

lemma edgeAct_mk₁ {X Y : FinPointed.{u}ᵒᵖ} (f : X ⟶ Y) (a : ℕ) :
    edgeAct (ComposableArrows.mk₁ f) a = f.unop.act a := rfl

lemma isValid_mk₀_iff {X : FinPointed.{u}ᵒᵖ} {a : ℕ} :
    tuple.IsValid (ComposableArrows.mk₀ X) a ↔ a < X.unop.len + 1 := by
  have h : edgeAct (finPointedOp.σ 0 (ComposableArrows.mk₀ X)) a =
      FinPointed.Hom.act (𝟙 X.unop) a :=
    congrArg (FinPointed.Hom.act · a) (congrArg Quiver.Hom.unop rfl)
  change edgeAct (finPointedOp.σ 0 _) a = a ↔ _
  rw [h]
  refine ⟨fun h ↦ h ▸ FinPointed.Hom.act_lt _ _, FinPointed.act_id_of_lt⟩

end finPointedOp

lemma _root_.TauCeti.FinPointed.Hom.IsInert.existsUnique_act {m n : FinPointed.{u}} {f : m ⟶ n}
    (hf : f.IsInert) {x : ℕ} (hx : x < n.len + 1) (hx₀ : x ≠ 0) :
    ∃! a, a < m.len + 1 ∧ f.act a = x := by
  obtain ⟨i, hi, hi'⟩ := hf.existsUnique (j := ⟨x, hx⟩) (fun h ↦ hx₀ (congrArg Fin.val h))
  refine ⟨i, ⟨i.isLt, by rw [FinPointed.Hom.act_val, hi]⟩, fun a ⟨ha, ha'⟩ ↦ ?_⟩
  exact congrArg Fin.val (hi' ⟨a, ha⟩ (Fin.ext ((f.act_of_lt ha).symm.trans ha')))

namespace corrOperad

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The opposite of an edge `e` of `N(Fin_*)` which starts at the image of `x`, as an edge which
ends at the image of the tuple underlying `x`. -/
noncomputable def edgeOp {x : (corrOperad C E) _⦋0⦌} {t : (nerve FinPointed.{u}) _⦋0⦌}
    (e : Edge ((proj C E).app _ x) t) : finPointedOp.Edge (ComposableArrows.mk₀ (op e.edge.right))
      ((tuple.proj C).app _ (corr.obj x)) := by
  refine .mk (ComposableArrows.mk₁ e.edge.hom.op) (ComposableArrows.ext₀ rfl) ?_
  refine .trans ?_ (corr.toNerve_app_zero (tuple.proj C) (F := tuple.edges E)
    (fun _ he ↦ he.1) x).symm
  refine ComposableArrows.ext₀ ?_
  exact congrArg (fun F : ComposableArrows FinPointed.{u} 0 ↦ op (F.obj 0)) e.src_eq

lemma edgeOp_edge {x : (corrOperad C E) _⦋0⦌} {t : (nerve FinPointed.{u}) _⦋0⦌}
    (e : Edge ((proj C E).app _ x) t) :
    (edgeOp e).edge = ComposableArrows.mk₁ e.edge.hom.op := rfl

/-- Every element other than the basepoint has exactly one preimage under an inert map. -/
lemma existsUnique_edgeAct_edgeOp {x : (corrOperad C E) _⦋0⦌} {t : (nerve FinPointed.{u}) _⦋0⦌}
    (e : Edge ((proj C E).app _ x) t) (he : FinPointed.inert e.edge.hom) (a : ℕ)
    (ha : tuple.IsValid (ComposableArrows.mk₀ (op e.edge.right)) a) (ha₀ : a ≠ 0) :
    ∃! b, tuple.IsValid ((tuple.proj C).app _ (corr.obj x)) b ∧
      finPointedOp.edgeAct (edgeOp e).edge b = a := by
  rw [finPointedOp.isValid_mk₀_iff] at ha
  obtain ⟨b, hb, hb'⟩ := FinPointed.Hom.IsInert.existsUnique_act
    ((FinPointed.inert_iff _).1 he) ha ha₀
  have H (c : ℕ) : tuple.IsValid ((tuple.proj C).app _ (corr.obj x)) c ↔
      c < e.edge.left.len + 1 := by
    rw [← (edgeOp e).tgt_eq, edgeOp_edge]
    exact finPointedOp.isValid_mk₀_iff (X := op e.edge.left)
  rw [edgeOp_edge]
  exact ⟨b, ⟨(H b).2 hb.1, hb.2⟩, fun c hc ↦ hb' c ⟨(H c).1 hc.1, hc.2⟩⟩

variable [Quasicategory C]

/-- Cartesian lifts of a map of pointed sets to tuples give coCartesian lifts to correspondences of
tuples. The lift is a span whose first leg is Cartesian and whose second leg is an identity. -/
theorem exists_isCoCartesian_lift_of_isCartesian (hE : IsGeometricSetup C E)
    {x : (corrOperad C E) _⦋0⦌} {t : (nerve FinPointed.{u}) _⦋0⦌}
    (e : Edge ((proj C E).app _ x) t) {w : (tuple C) _⦋0⦌} (f : (tuple C).Edge w (corr.obj x))
    (hf : f.IsCartesian (tuple.proj C)) (hfe : (tuple.proj C).app _ f.edge = (edgeOp e).edge) :
    ∃ (y : (corrOperad C E) _⦋0⦌) (g : (corrOperad C E).Edge x y),
      g.IsCoCartesian (proj C E) ∧ (g.map (proj C E)).edge = e.edge ∧
        corr.fstLeg g.edge = f.edge ∧ corr.sndLeg g.edge = (tuple C).σ 0 w := by
  obtain ⟨y, g, hg, hge, -, h₁, h₂⟩ := corr.exists_isCoCartesian_lift (tuple.proj C)
    (tuple.isGeometricSetup_edges hE) (fun _ he ↦ he.1) e f hf hfe
  exact ⟨y, g, hg, hge, h₁, h₂⟩

/-- **coCartesian lifts of inert maps to correspondences of tuples.** -/
theorem exists_isCoCartesian_lift (hE : IsGeometricSetup C E) {x : (corrOperad C E) _⦋0⦌}
    {t : (nerve FinPointed.{u}) _⦋0⦌} (e : Edge ((proj C E).app _ x) t)
    (he : FinPointed.inert e.edge.hom) :
    ∃ (y : (corrOperad C E) _⦋0⦌) (f : (corrOperad C E).Edge x y),
      f.IsCoCartesian (proj C E) ∧ (f.map (proj C E)).edge = e.edge := by
  obtain ⟨w, f, hf, hfe, -, -⟩ := tuple.exists_isCartesian_lift_of_existsUnique (corr.obj x)
    (edgeOp e) (existsUnique_edgeAct_edgeOp e he)
  obtain ⟨y, g, hg, hge, -⟩ := exists_isCoCartesian_lift_of_isCartesian hE e f hf hfe
  exact ⟨y, g, hg, hge⟩

/-- Inert maps have coCartesian lifts to correspondences of tuples. -/
theorem hasInertCoCartesianLifts_proj (hE : IsGeometricSetup C E) :
    HasInertCoCartesianLifts (proj C E) where
  exists_isCoCartesian_lift_of_inert e he := exists_isCoCartesian_lift hE e he

end corrOperad

end SSet
