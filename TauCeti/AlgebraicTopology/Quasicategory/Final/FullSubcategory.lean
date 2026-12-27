/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Join

/-!
# Final full subcategories

Let `E` be a simplicial set and `P` a predicate on its vertices. If every finite diagram in `E`
has a cocone whose apex satisfies `P`, then the inclusion of the full subcategory on `P` is final
(`SSet.isFinal_fullEnhancedSubcategory_ι_of_finite`).

For a vertex `y` of `E`, a finite diagram `a` in the comma simplicial set of the inclusion under
`y` is a diagram `Δ[0] ⋆ A ⟶ E` with cone point `y` and with base in the full subcategory. A
cocone under it with apex satisfying `P` is a map `Δ[0] ⋆ (A ⋆ Δ[0]) ⟶ E`, that is, an extension of
`a` to `A ⋆ Δ[0]`. Hence `a` factors through a weakly contractible simplicial set, and the comma
simplicial set is weakly contractible.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

variable {E : SSet.{u}} {P : E _⦋0⦌ → Prop}

/-- Every vertex of `K ⋆ Δ[0]` is a vertex of `K` or the cone point, so a map out of `K ⋆ Δ[0]`
lands in a full subcategory if it does so on both parts. -/
private lemma range_join_le {A : SSet.{u}} (b : join A Δ[0] ⟶ E)
    (hl : ∀ a : A _⦋0⦌, P (b.app _ ((join.inl _ _).app _ a)))
    (hr : P (yonedaEquiv (join.inr _ _ ≫ b))) :
    Subcomplex.range b ≤ E.fullEnhancedSubcategory P := by
  rw [range_le_fullEnhancedSubcategory_iff]
  intro y
  obtain ⟨x, rfl⟩ := yonedaEquiv.surjective y
  obtain ⟨l, rfl⟩ | ⟨a, rfl⟩ : (∃ l, x = l ≫ join.inr A Δ[0]) ∨ ∃ a, x = a ≫ join.inl A Δ[0] := by
    by_cases h : yonedaEquiv (join.homEquiv x).p 0 = 0
    · refine .inr ?_
      have hx : x ≫ join.π _ _ = const (stdSimplex.const 1 0 _) := by
        rw [← join.homEquiv_p]
        refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact h
      obtain ⟨a, ha⟩ := join.exists_comp_inl_eq_iff.2 hx
      exact ⟨a, ha.symm⟩
    · exact .inl (join.exists_eq_comp_inr x h)
  · rw [stdSimplex.isTerminalObj₀.hom_ext l (𝟙 _), Category.id_comp, ← yonedaEquiv_comp]
    exact hr
  · rw [yonedaEquiv_comp]
    exact hl _

/-- If every finite diagram in `E` has a cocone whose apex satisfies `P`, the inclusion of the full
subcategory on `P` is final. -/
theorem isFinal_fullEnhancedSubcategory_ι_of_finite
    (h : ∀ ⦃K : SSet.{u}⦄ [Finite K.N] (p : K ⟶ E),
      ∃ c : (coslice p) _⦋0⦌, P ((coslice.π p).app _ c)) :
    IsFinal (E.fullEnhancedSubcategory P).ι := by
  refine (isFinal_iff _).2 fun y ↦ ?_
  rw [isWeaklyContractible_iff_forall_finite_exists_comp_eq]
  intro A _ a
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have : Finite (join Δ[0] A).N := (hasCardinalLT_aleph0_iff.{u} _).1
    (hasCardinalLT_N_join (hasCardinalLT_of_finite _ _ le_rfl)
      (hasCardinalLT_of_finite A.N _ le_rfl))
  obtain ⟨c, hc⟩ := h (join.map (𝟙 _) a ≫ comma.coneMap (E.fullEnhancedSubcategory P).ι y)
  let d : join Δ[0] (join A Δ[0]) ⟶ E :=
    (join.associator _ _ _).inv ≫ (coslice.objEquiv c).val
  have hd : join.map (𝟙 _) (join.inl _ _) ≫ d =
      join.map (𝟙 _) a ≫ comma.coneMap (E.fullEnhancedSubcategory P).ι y := by
    rw [← join.inl_associator_hom, Category.assoc, Iso.hom_inv_id_assoc,
      (coslice.objEquiv c).property]
  have hd₀ : join.inl _ _ ≫ d = const y := by
    rw [← Category.id_comp (join.inl Δ[0] (join A Δ[0]) ≫ d),
      ← join.inl_map_assoc (𝟙 (Δ[0] : SSet)) (join.inl A Δ[0]) d, hd, join.inl_map_assoc,
      Category.id_comp, comma.inl_coneMap]
  have hl : join.inl _ _ ≫ join.inr _ _ ≫ d =
      a ≫ comma.π _ y ≫ (E.fullEnhancedSubcategory P).ι := by
    rw [← join.inr_map_assoc, hd, join.inr_map_assoc, comma.inr_coneMap]
  have hr : Subcomplex.range (join.inr _ _ ≫ d) ≤ E.fullEnhancedSubcategory P := by
    refine range_join_le _ (fun x ↦ ?_) ?_
    · rw [← NatTrans.comp_app_apply, hl, ← Category.assoc, NatTrans.comp_app_apply]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (Subtype.property _)
    · rw [join.inr_inr_associator_inv_assoc]
      rwa [coslice.π_app] at hc
  refine ⟨join A Δ[0], inferInstance, join.inl _ _,
    comma.lift (Subcomplex.lift _ hr) d hd₀ (Subcomplex.lift_ι _ _).symm, ?_⟩
  apply comma.hom_ext
  · rw [← cancel_mono (E.fullEnhancedSubcategory P).ι, Category.assoc, Category.assoc,
      comma.lift_π_assoc,
      Subcomplex.lift_ι, hl, Category.assoc]
  · rw [← Category.id_comp (𝟙 (Δ[0] : SSet)), join.map_comp, Category.assoc,
      comma.map_lift_coneMap, hd, Category.id_comp]

/-- If every small diagram in `E` has a cocone whose apex satisfies `P`, the inclusion of the full
subcategory on `P` is final. -/
theorem isFinal_fullEnhancedSubcategory_ι
    (h : ∀ ⦃K : SSet.{u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ E),
      ∃ c : (coslice p) _⦋0⦌, P ((coslice.π p).app _ c)) :
    IsFinal (E.fullEnhancedSubcategory P).ι :=
  isFinal_fullEnhancedSubcategory_ι_of_finite fun K _ p ↦ by
    obtain ⟨T, ⟨e⟩⟩ := small_of_hasCardinalLT.{0, u} (X := K)
      ((hasCardinalLT_aleph0_iff.{0} _).2 inferInstance)
    have : Small.{w} (Σ n : ℕ, K _⦋n⦌) := ⟨ULift T, ⟨e.trans Equiv.ulift.symm⟩⟩
    exact h p

end SSet
