/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Cocones in the nerve with a terminal cone point

A map to the nerve of a category is determined by its values on edges. It follows that a map
`X ⋆ Δ[0] ⟶ nerve K` that sends the cone point to a terminal object is determined by its restriction
to `X`. In particular, there is a unique map from `nerve D ⋆ Δ[0]` to the nerve of the category
obtained from `D` by adding a terminal object that extends the inclusion of `D` and preserves the
cone point, and it is natural in `D`.

## Main definitions

* `CategoryTheory.nerve.joinWithTerminal D`: the map `nerve D ⋆ Δ[0] ⟶ nerve (WithTerminal D)`.

## Main results

* `CategoryTheory.nerve.hom_ext_of_edges`: maps to a nerve that agree on edges are equal.
* `CategoryTheory.nerve.join_hom_ext_of_isTerminal`: maps from a cone that send the cone point to a
  terminal object and agree on the base are equal.
-/

public section

open CategoryTheory Limits Opposite Simplicial SSet

universe w v u

namespace CategoryTheory.nerve

/-- Maps to the nerve of a category that agree on edges are equal. -/
lemma hom_ext_of_edges {K : Type u} [Category.{v} K] {X : SSet.{max u v}} {f f' : X ⟶ nerve K}
    (h : ∀ e : X _⦋1⦌, f.app _ e = f'.app _ e) : f = f' := by
  ext ⟨n⟩ x
  let F : ComposableArrows K n.len := f.app _ x
  let F' : ComposableArrows K n.len := f'.app _ x
  have key (i j : Fin (n.len + 1)) (hij : i ≤ j) :
      (nerve K).map (SimplexCategory.mkOfLe i j hij).op F =
        (nerve K).map (SimplexCategory.mkOfLe i j hij).op F' :=
    (NatTrans.naturality_apply f (SimplexCategory.mkOfLe i j hij).op x).symm.trans
      ((h _).trans (NatTrans.naturality_apply f' (SimplexCategory.mkOfLe i j hij).op x))
  refine Functor.ext (F := F) (G := F') (fun i ↦ Functor.congr_obj (key i i le_rfl) 0)
    fun i j g ↦ ?_
  exact Functor.congr_hom (key i j (leOfHom g)) (homOfLE (Fin.zero_le 1))

/-- A map from a cone to the nerve of a category that sends the cone point to a terminal object is
determined by its restriction to the base. -/
lemma join_hom_ext_of_isTerminal {K : Type u} [Category.{v} K] {X : SSet.{max u v}}
    {f f' : join X Δ[0] ⟶ nerve K} {t : K} (ht : IsTerminal t)
    (hf : join.inr _ _ ≫ f = const (nerveEquiv.symm t))
    (hf' : join.inr _ _ ≫ f' = const (nerveEquiv.symm t))
    (h : join.inl _ _ ≫ f = join.inl _ _ ≫ f') : f = f' := by
  have hv (v) : f.app (op ⦋0⦌) v = f'.app (op ⦋0⦌) v := by
    by_cases hv : v ∈ (joinFiber (join.univ X Δ[0]).p 0).obj _
    · rw [← join.inl_app_univ_left_app v hv]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
    · have hv' := (notMem_joinFiber_zero_iff_mem_one _).1 hv
      rw [← join.inr_app_univ_right_app v hv']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf.trans hf'.symm) _) _
  refine hom_ext_of_edges fun e ↦ ?_
  let e' := SSet.Edge.mk' e
  by_cases he : (join X Δ[0]).δ 0 e ∈ (joinFiber (join.univ X Δ[0]).p 0).obj _
  · rw [← join.inl_app_univ_left_app e (join.edge_mem_joinFiber_zero e' he)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
  · have he' := (notMem_joinFiber_zero_iff_mem_one _).1 he
    let F : ComposableArrows K 1 := f.app _ e
    let F' : ComposableArrows K 1 := f'.app _ e
    have hδ (k : join X Δ[0] ⟶ nerve K) (i : Fin 2) :
        k.app (op ⦋0⦌) ((join X Δ[0]).δ i e) = (nerve K).δ i (k.app _ e) :=
      NatTrans.naturality_apply k (SimplexCategory.δ i).op e
    have h₀ : F.left = F'.left :=
      congrArg nerveEquiv ((hδ f 1).symm.trans ((hv _).trans (hδ f' 1)))
    have h₁ : F.right = F'.right :=
      congrArg nerveEquiv ((hδ f 0).symm.trans ((hv _).trans (hδ f' 0)))
    have ht' : F'.right = t := by
      refine (congrArg nerveEquiv (hδ f' 0)).symm.trans ?_
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hf' (op ⦋0⦌))
        ((join.univ X Δ[0]).right.app _ ⟨_, he'⟩)
      rw [comp_app, ConcreteCategory.comp_apply, join.inr_app_univ_right_app _ he'] at h₂
      rw [h₂]
      rfl
    exact ComposableArrows.ext₁ (F := F) (G := F') h₀ h₁
      ((ht.ofIso (eqToIso (h₁.trans ht').symm)).hom_ext _ _)

private lemma exists_joinWithTerminal (D : Type w) [SmallCategory D] :
    ∃ φ : join (nerve D) Δ[0] ⟶ nerve (WithTerminal D),
    join.inl _ _ ≫ φ = nerveMap WithTerminal.incl ∧
      join.inr _ _ ≫ φ = const (nerveEquiv.symm WithTerminal.star) := by
  have h : (nerve (WithTerminal D)).IsTerminalVertex (nerveEquiv.symm WithTerminal.star) :=
    (nerve.isTerminalVertex_iff _).2 ⟨WithTerminal.starTerminal⟩
  obtain ⟨c, hc⟩ := h.exists_coslice_π_app_eq (nerveMap (WithTerminal.incl (C := D)))
  refine ⟨(coslice.objEquiv c).val, (coslice.objEquiv c).property, ?_⟩
  rw [eq_const_yonedaEquiv (join.inr _ _ ≫ _), ← coslice.π_app, hc]

/-- The cocone on the nerve of `D` in the nerve of the category obtained from `D` by adding a
terminal object, as a map from the join. -/
noncomputable def joinWithTerminal (D : Type w) [SmallCategory D] :
    join (nerve D) Δ[0] ⟶ nerve (WithTerminal D) :=
  (exists_joinWithTerminal D).choose

variable {D : Type w} [SmallCategory D]

@[reassoc (attr := simp)]
lemma inl_joinWithTerminal :
    join.inl _ _ ≫ joinWithTerminal D = nerveMap WithTerminal.incl :=
  (exists_joinWithTerminal D).choose_spec.1

@[reassoc (attr := simp)]
lemma inr_joinWithTerminal :
    join.inr _ _ ≫ joinWithTerminal D = const (nerveEquiv.symm WithTerminal.star) :=
  (exists_joinWithTerminal D).choose_spec.2

/-- The cocone on the nerve of `D` is natural in `D`. -/
@[reassoc]
lemma join_map_nerveMap_joinWithTerminal {D' : Type w} [SmallCategory D'] (G : D' ⥤ D) :
    join.map (nerveMap G) (𝟙 _) ≫ joinWithTerminal D =
      joinWithTerminal D' ≫ nerveMap (WithTerminal.map G) := by
  refine join_hom_ext_of_isTerminal WithTerminal.starTerminal ?_ ?_ ?_
  · rw [join.inr_map_assoc, Category.id_comp, inr_joinWithTerminal]
  · rw [inr_joinWithTerminal_assoc]
    exact const_comp _ _
  · rw [join.inl_map_assoc, inl_joinWithTerminal, inl_joinWithTerminal_assoc]
    rfl

end CategoryTheory.nerve
