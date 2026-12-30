/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg

/-!
# Families over a cone with strict Segal target

Let `S` be a strict Segal simplicial set, such as the nerve of a category, and let
`b : A × (K ⋆ Δ[0]) ⟶ S` be a family of cocones. If the restriction of `b` to every leg
`A × ({k} ⋆ Δ[0])` is constant in the direction of the leg, then `b` is constant in the direction
of `K ⋆ Δ[0]`: an edge `k ⟶ k'` of `K` is sent to an edge whose composite with an identity is an
identity.

## Main results

* `SSet.join.eq_fst_comp_of_isStrictSegal`
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.join

variable {K S : SSet.{u}}

/-- An edge of the cocone `K ⋆ Δ[0]` is an edge of `K`, or it is an edge of a leg. -/
private lemma exists_edge_eq (y : Δ[1] ⟶ join K Δ[0]) :
    (∃ a : Δ[1] ⟶ K, y = a ≫ inl _ _) ∨ (∃ a : Δ[1] ⟶ Δ[0], y = a ≫ inr _ _) ∨
      ∃ (k : K _⦋0⦌) (a : Δ[1] ⟶ join Δ[0] Δ[0]), y = a ≫ map (const k) (𝟙 _) := by
  have hm : yonedaEquiv (y ≫ π K Δ[0]) 0 ≤ yonedaEquiv (y ≫ π K Δ[0]) 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le _)
  have hconst (i : Fin 2) (h₀ : yonedaEquiv (y ≫ π K Δ[0]) 0 = i)
      (h₁ : yonedaEquiv (y ≫ π K Δ[0]) 1 = i) : y ≫ π K Δ[0] = const (stdSimplex.const 1 i _) :=
    stdSimplex.eq_const_of_forall_yonedaEquiv_apply (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  by_cases h₁ : yonedaEquiv (y ≫ π K Δ[0]) 1 = 0
  · obtain ⟨a, rfl⟩ := exists_comp_inl_eq_iff.2 (hconst 0 (Fin.le_zero_iff.1 (hm.trans h₁.le)) h₁)
    exact .inl ⟨a, rfl⟩
  replace h₁ := Fin.eq_one_of_ne_zero _ h₁
  by_cases h₀ : yonedaEquiv (y ≫ π K Δ[0]) 0 = 0
  · obtain ⟨x, k, rfl⟩ := exists_eq_map_const y h₀ h₁
    refine .inr (.inr ⟨x, (stdSimplexIso 0 0).inv, ?_⟩)
    rw [stdSimplex.isTerminalObj₀.hom_ext (const k) (𝟙 _)]
  · obtain ⟨a, rfl⟩ := exists_comp_inr_eq_iff.2 (hconst 1 (Fin.eq_one_of_ne_zero _ h₀) h₁)
    exact .inr (.inl ⟨a, rfl⟩)

/-- **Families of cocones over a constant base.** A map `A × (K ⋆ Δ[0]) ⟶ S` to a strict Segal
simplicial set factors through the projection to `A` if its restrictions to the legs and to the
cone point do. -/
theorem eq_fst_comp_of_isStrictSegal [S.IsStrictSegal] {A : SSet.{u}} {ε : A ⟶ S}
    {b : A ⊗ join K Δ[0] ⟶ S} (hr : A ◁ inr _ _ ≫ b = fst _ _ ≫ ε)
    (h : ∀ k : K _⦋0⦌, A ◁ map (const k : Δ[0] ⟶ K) (𝟙 Δ[0]) ≫ b = fst _ _ ≫ ε) :
    b = fst _ _ ≫ ε := by
  -- The value of `b` on an edge that comes from a leg.
  have hleg (d : A _⦋1⦌) (k : K _⦋0⦌) (a : (join Δ[0] Δ[0]) _⦋1⦌) :
      b.app _ (d, (map (const k) (𝟙 _)).app _ a) = ε.app _ d :=
    congrArg (fun f : A ⊗ join Δ[0] Δ[0] ⟶ S ↦ f.app _ (d, a)) (h k)
  -- An edge with degenerate underlying simplex is the identity of its source.
  have key {u v : S _⦋0⦌} (m : Edge u v) (w : S _⦋0⦌) (h : m.edge = S.σ 0 w) :
      m.edge = (Edge.id u).edge := by
    have h' := m.src_eq
    rw [h] at h'
    rw [h, Edge.id_edge, ← h']
    exact congrArg _ (δ_comp_σ_succ'_apply (i := 0) rfl w).symm
  refine IsStrictSegal.hom_ext fun ⟨d, y⟩ ↦ ?_
  obtain ⟨y, rfl⟩ := yonedaEquiv.surjective y
  change b.app _ (d, yonedaEquiv y) = ε.app _ d
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨k, a, rfl⟩ := exists_edge_eq y
  · let u : K ⟶ slice (inr K Δ[0]) := slice.homEquiv.symm ⟨𝟙 _, Category.comp_id _⟩
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
    have hu (x : K _⦋0⦌) : ∃ c : (join Δ[0] Δ[0]) _⦋1⦌, (slice.leg (u.app _ x) pt).edge =
        (map (const x : Δ[0] ⟶ K) (𝟙 _)).app _ c := by
      refine ⟨yonedaEquiv (stdSimplexIso 0 0).inv, ?_⟩
      rw [slice.leg_edge, ← yonedaEquiv_comp, slice.objEquiv_app_coe, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply, yonedaEquiv_symm_zero, Category.comp_id, map_id, Category.id_comp]
    let η := (Edge.mk' (yonedaEquiv a)).map u
    let c := ((Edge.CompStruct.compId (Edge.mk' d)).tensor (slice.legCompStruct η pt)).map b
    have hη : (η.map (slice.π _)).edge = yonedaEquiv (a ≫ inl _ _) := by
      change (slice.π _).app _ (u.app _ (yonedaEquiv a)) = _
      rw [← NatTrans.comp_app_apply, slice.comp_π, Equiv.apply_symm_apply, Category.comp_id,
        yonedaEquiv_comp]
    obtain ⟨z₀, hz₀⟩ := hu (K.δ 1 (yonedaEquiv a))
    obtain ⟨z₁, hz₁⟩ := hu (K.δ 0 (yonedaEquiv a))
    have h₁ := c.edge_eq_of_isStrictSegal (Edge.CompStruct.compId _) rfl (by
      refine key _ (ε.app _ (A.δ 0 d)) ?_
      refine (congrArg (fun z ↦ b.app _ (A.σ 0 (A.δ 0 d), z)) hz₁).trans ((hleg _ _ z₁).trans ?_)
      exact σ_naturality_apply _ _ _)
    change b.app _ (d, _) = b.app _ (d, _) at h₁
    rw [hη] at h₁
    rw [← h₁]
    exact (congrArg (fun z ↦ b.app _ (d, z)) hz₀).trans (hleg d _ z₀)
  · exact congrArg (fun f : A ⊗ Δ[0] ⟶ S ↦ f.app _ (d, yonedaEquiv a)) hr
  · rw [yonedaEquiv_comp]
    exact hleg d k _

end SSet.join
