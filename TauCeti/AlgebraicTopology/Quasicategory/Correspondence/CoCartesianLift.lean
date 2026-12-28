/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Span
import TauCeti.AlgebraicTopology.Quasicategory.Core

/-!
# coCartesian lifts to correspondences

Let `q : D ⟶ N(Bᵒᵖ)` be a categorical fibration and `(D, F)` a geometric setup such that `q` sends
the edges in `F` to isomorphisms. If `f : w ⟶ x` is a `q`-Cartesian edge over the opposite of a
morphism `α` of `B`, then the span `x ⟵ w ⟶ w`, whose second leg is the identity, is a coCartesian
lift of `α` to `corr D F` (`SSet.corr.exists_isCoCartesian_lift`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {B : Type u} [SmallCategory B]

private lemma eqToHom_comp_op {X Y Z : Bᵒᵖ} {a b : B} (α : a ⟶ b) (hX : X = op b) (hY : Y = op a)
    (hZ : Z = op b) : eqToHom hX ≫ α.op ≫ eqToHom hY.symm =
      (eqToHom hX ≫ 𝟙 _ ≫ eqToHom hZ.symm) ≫
        (eqToHom (congrArg unop hY) ≫ α ≫ eqToHom (congrArg unop hZ).symm).op := by
  subst hX hY hZ
  simp

/-- A diagram of a span whose second leg is an identity projects to its first leg. -/
lemma diagonal_eq_mk₁ (G : Index.{u} ⦋1⦌ ⥤ Bᵒᵖ) (hG : IsLocal G) {a b : B} (α : a ⟶ b)
    (h₁ : (nerveMap G).app _ (yonedaEquiv left) = ComposableArrows.mk₁ α.op)
    (h₂ : (nerveMap G).app _ (yonedaEquiv right) = ComposableArrows.mk₁ (𝟙 (op b))) :
    diagonal G hG = ComposableArrows.mk₁ α := by
  have o₀ : G.obj (interval 0 0 le_rfl) = op a := congrArg (fun F ↦ F.obj 1) h₁
  have o₁ : G.obj (interval 1 1 le_rfl) = op b := congrArg (fun F ↦ F.obj 1) h₂
  have o : G.obj (interval 0 1 (Fin.zero_le _)) = op b := congrArg (fun F ↦ F.obj 0) h₁
  have m₁ : G.map (incl (Fin.zero_le 1) le_rfl le_rfl (Fin.zero_le 1)) =
      eqToHom o ≫ α.op ≫ eqToHom o₀.symm := Functor.congr_hom h₁ (homOfLE (Fin.zero_le 1))
  have m₂ : G.map (incl (Fin.zero_le 1) le_rfl (Fin.zero_le 1) le_rfl) =
      eqToHom o ≫ 𝟙 _ ≫ eqToHom o₁.symm := Functor.congr_hom h₂ (homOfLE (Fin.zero_le 1))
  refine ComposableArrows.ext₁ (congrArg unop o₀) (congrArg unop o₁) ?_
  have := hG 0 1 (Fin.zero_le _)
  change (inv (G.map (incl _ le_rfl _ le_rfl)) ≫ G.map (incl _ le_rfl le_rfl _)).unop = _
  apply Quiver.Hom.op_inj
  rw [Quiver.Hom.op_unop, IsIso.inv_comp_eq]
  refine m₁.trans ((eqToHom_comp_op α o o₀ o₁).trans ?_)
  exact congrArg (· ≫ _) m₂.symm

variable {D : SSet.{u}} (q : D ⟶ nerve Bᵒᵖ) {F : Set (D _⦋1⦌)}

lemma nerveMap_functorOfDiagram_app {n : SimplexCategory} (s : shape.{u}.obj n ⟶ D)
    {m : SimplexCategoryᵒᵖ} (y : (shape.obj n).obj m) :
    (nerveMap (functorOfDiagram (s ≫ q))).app _ y = q.app _ (s.app _ y) := by
  rw [nerveMap_functorOfDiagram]
  rfl

/-- The projection of a span whose second leg lies over an identity. -/
lemma toNerve_app_eq_mk₁ (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence)
    (s : (corr D F) _⦋1⦌) {a b : B} (α : a ⟶ b)
    (h₁ : q.app _ (fstLeg s) = ComposableArrows.mk₁ α.op)
    (h₂ : q.app _ (sndLeg s) = ComposableArrows.mk₁ (𝟙 (op b))) :
    (toNerve q hF).app _ s = ComposableArrows.mk₁ α := by
  refine diagonal_eq_mk₁ _ (isLocal_functorOfDiagram q hF s.property) α ?_ ?_
  · exact (nerveMap_functorOfDiagram_app q s.val (yonedaEquiv left)).trans
      ((congrArg _ (yonedaEquiv_comp left s.val).symm).trans h₁)
  · exact (nerveMap_functorOfDiagram_app q s.val (yonedaEquiv right)).trans
      ((congrArg _ (yonedaEquiv_comp right s.val).symm).trans h₂)

/-- The projection of an object. -/
lemma toNerve_app_zero (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence)
    (x : (corr D F) _⦋0⦌) :
    q.app _ (obj x) = ComposableArrows.mk₀ (op (((toNerve q hF).app _ x).obj 0)) := by
  refine ComposableArrows.ext₀ ?_
  refine .trans ?_ (op_unop _).symm
  exact (congrArg (fun F ↦ F.obj 0) (nerveMap_functorOfDiagram_app q x.val (m := op ⦋0⦌)
    (ComposableArrows.mk₀ (interval 0 0 le_rfl)))).symm

/-- A Cartesian edge `f : w ⟶ x` over the opposite of a morphism `α` gives a coCartesian lift of
`α` to correspondences, the span `x ⟵ w ⟶ w`. -/
theorem exists_isCoCartesian_lift [Quasicategory D] [CategoricalFibration q]
    (hE : IsGeometricSetup D F) (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence)
    {x : (corr D F) _⦋0⦌} {t : (nerve B) _⦋0⦌} (e : Edge ((toNerve q hF).app _ x) t)
    {w : D _⦋0⦌} (f : D.Edge w (obj x)) (hf : f.IsCartesian q)
    (hfe : q.app _ f.edge = ComposableArrows.mk₁ e.edge.hom.op) :
    ∃ (y : (corr D F) _⦋0⦌) (g : (corr D F).Edge x y), g.IsCoCartesian (toNerve q hF) ∧
      (g.map (toNerve q hF)).edge = e.edge ∧ obj y = w ∧ fstLeg g.edge = f.edge ∧
        sndLeg g.edge = D.σ 0 w := by
  obtain ⟨y, hy⟩ := (objEquiv hE).surjective w
  change obj y = w at hy
  subst hy
  obtain ⟨g, hg⟩ := (span_bijective hE (x := x) (y := y)).surjective
    { fst := f.edge
      snd := D.σ 0 (obj y)
      apex_eq := f.src_eq.trans (δ_comp_σ_succ_apply 0 _).symm
      fst_eq := f.tgt_eq
      snd_eq := δ_comp_σ_self_apply 0 _
      mem := hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _) }
  have h₁ : fstLeg g.edge = f.edge := congrArg Span.fst hg
  have h₂ : sndLeg g.edge = D.σ 0 (obj y) := congrArg Span.snd hg
  refine ⟨y, g, isCoCartesian_toNerve q hE hF g (hf.of_edge_eq h₁.symm) ?_, ?_, rfl, h₁, h₂⟩
  · exact (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.mk'_edge, h₂]; rfl)).1
      (Edge.isEquivalence_id (obj y))
  · have he : ComposableArrows.mk₁ e.edge.hom = e.edge := ComposableArrows.ext₁ rfl rfl (by simp)
    refine .trans ?_ he
    refine toNerve_app_eq_mk₁ q hF g.edge e.edge.hom (h₁ ▸ hfe) ?_
    rw [h₂, σ_naturality_apply, ← f.src_eq, δ_naturality_apply, hfe]
    refine .trans (congrArg _ ?_) (nerve.σ_zero_nerveEquiv_symm _)
    exact ComposableArrows.ext₀ rfl

end SSet.corr
