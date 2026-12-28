/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanAnima
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Transport of the apex in families of correspondences

An edge of the twisted arrow parameter is a three-simplex. Over the string
0011 the maps from [0,3] to [1,3] and from [1,3] to [1,2] are equivalences:
each is pulled back from a fixed endpoint. Their composite is the map of apices.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.spanAnima

variable {K C : SSet.{u}} {E : Set (C _⦋1⦌)} {x y : C _⦋0⦌}

lemma fixed_edge {s : shape.obj ⦋1⦌ ⊗ K ⟶ C} {z : (shape.obj ⦋1⦌) _⦋0⦌}
    (h : lift (const z) (𝟙 K) ≫ s = const x) (e : K _⦋1⦌) :
    (Edge.mk' (s.app _ ((const z).app _ e, e))).IsEquivalence := by
  have w : s.app _ ((const z).app _ e, e) = C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x :=
    congrArg (fun f : K ⟶ C ↦ f.app (op ⦋1⦌) e) h
  rw [w]
  exact Edge.isEquivalence_mk'_map_of_eq x _ rfl

lemma fixed_edge_map {s : shape.obj ⦋1⦌ ⊗ K ⟶ C} {z : (shape.obj ⦋1⦌) _⦋0⦌}
    (h : lift (const z) (𝟙 K) ≫ s = const x) (f : Δ[1] ⟶ K) :
    (Edge.mk' (yonedaEquiv (lift (const z) f ≫ s))).IsEquivalence :=
  fixed_edge h (yonedaEquiv f)

variable [Quasicategory C]

lemma cartesian_flip {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : (square.edgeSnd τ 1).IsEquivalence) :
    IsPullbackSquare τ ↔ (square.edgeSnd τ 0).IsEquivalence := by
  rw [← square.isPullbackSquare_flip_iff, square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge τ 1)).2 h)]
  exact Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_flip_edge _ _)

private lemma invertible_diag (τ : Δ[1] ⊗ Δ[1] ⟶ C)
    (h : (square.edgeFst τ 0).IsEquivalence) (k : (square.edgeSnd τ 1).IsEquivalence) :
    (Edge.mk' (yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ τ))).IsEquivalence := by
  rw [← prodStdSimplex₁.δ_one_ι_zero_eq_lift, prodStdSimplex₁.δ_one_ι_zero,
    Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  exact Edge.isEquivalence_mk'_δ_one _
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_zero_edge_eq_δ τ)).1 h)
    ((Edge.isEquivalence_iff_of_edge_eq (square.edgeSnd_one_edge_eq_δ τ)).1 k)

private abbrev split : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 1
private abbrev a : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 0 1 (by decide)
private abbrev b : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 2 3 (by decide)
private abbrev c : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 1 3 (by decide)
private abbrev d : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 1 2 (by decide)

private lemma fst_tip :
    lift (𝟙 _) (const (stdSimplex.const 1 1 (op ⦋0⦌))) ≫ rect.{u} a c (by decide) ≫
      shape.map split = const (tip 0) := by
  apply nerve.hom_ext_of_preorder
  intro z
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  fin_cases i <;> rfl

private lemma snd_tip :
    lift (const (stdSimplex.const 1 1 (op ⦋0⦌))) (𝟙 _) ≫ rect.{u} d b (by decide) ≫
      shape.map split = const (tip 1) := by
  apply nerve.hom_ext_of_preorder
  intro z
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  fin_cases i <;> rfl

private lemma diag_chain : yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ rect.{u} a b (by decide)) =
    Double.chain (m := ⦋1⦌) (𝟙 _) := by
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private lemma invertible_chain (t : shape.obj ⦋3⦌ ⟶ C) (h : IsSimplex E t)
    (h₀ : (square.edgeFst (rect a c (by decide) ≫ t) 1).IsEquivalence)
    (h₁ : (square.edgeSnd (rect d b (by decide) ≫ t) 1).IsEquivalence) :
    (Edge.mk' (t.app _ (Double.chain (m := ⦋1⦌) (𝟙 _)))).IsEquivalence := by
  have w₀ := (square.isPullbackSquare_iff_isEquivalence_edgeFst h₀).1
    (h.cartesian a c (by decide))
  have w₁ := (cartesian_flip h₁).1 (h.cartesian d b (by decide))
  have e₀ : (square.edgeFst (rect a b (by decide) ≫ t) 0).edge =
      (square.edgeFst (rect a c (by decide) ≫ t) 0).edge := by
    rw [square.edgeFst_edge, square.edgeFst_edge]
    rfl
  have e₁ : (square.edgeSnd (rect a b (by decide) ≫ t) 1).edge =
      (square.edgeSnd (rect d b (by decide) ≫ t) 0).edge := by
    rw [square.edgeSnd_edge, square.edgeSnd_edge]
    rfl
  have w := invertible_diag (rect a b (by decide) ≫ t)
    ((Edge.isEquivalence_iff_of_edge_eq e₀).2 w₀)
    ((Edge.isEquivalence_iff_of_edge_eq e₁).2 w₁)
  rw [← Category.assoc, yonedaEquiv_comp, diag_chain] at w
  exact w

private lemma apex_chain (e : K _⦋1⦌) : Double.chain.{u} (m := ⦋1⦌) split =
    (const apex).app _ e := by
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

/-- The map on apices along any edge of the twisted parameter is invertible. -/
theorem invertible_apex {s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C}
    (h : IsAdmissible E (raw s))
    (hx : lift (const (tip 0)) (𝟙 _) ≫ s = const x)
    (hy : lift (const (tip 1)) (𝟙 _) ≫ s = const y)
    (e : (twistedArrow.obj K) _⦋1⦌) :
    (Edge.mk' (s.app _ ((const apex).app _ e, e))).IsEquivalence := by
  let z : (Δ[1] ⊗ K) _⦋3⦌ := (stdSimplex.objEquiv.symm split, e)
  let t := diagram (raw s) z
  have ht : t = lift (shape.map split) (run (K := K) (n := ⦋3⦌) e) ≫ s := diagram_raw _ _ _
  have h₀ : (square.edgeFst (rect a c (by decide) ≫ t) 1).IsEquivalence := by
    rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeFst_edge, ht, comp_lift_assoc,
      comp_lift_assoc, fst_tip]
    exact fixed_edge_map hx _
  have h₁ : (square.edgeSnd (rect d b (by decide) ≫ t) 1).IsEquivalence := by
    rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeSnd_edge, ht, comp_lift_assoc,
      comp_lift_assoc, snd_tip]
    exact fixed_edge_map hy _
  have w := invertible_chain t (h _ z) h₀ h₁
  unfold t at w
  erw [diagram_chain (raw s) z (m := ⦋1⦌) (𝟙 _)] at w
  change (Edge.mk' ((raw s).app _ ((Δ[1] ⊗ K).map (𝟙 _) z))).IsEquivalence at w
  erw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at w
  rw [← apex_chain e]
  exact w

end SSet.corr.spanAnima
