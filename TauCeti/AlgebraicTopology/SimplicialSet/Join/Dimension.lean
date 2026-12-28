/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# The dimension of a join

The join of a simplicial set of dimension less than `a` and a simplicial set of dimension less than
`b` has dimension less than `a + b`.

## Main results

* `SSet.hasDimensionLT_of_jointly_surjective`: the dimension of a simplicial set with a covering.
* `SSet.hasDimensionLT_join`: the dimension of a join.
-/

public section

open CategoryTheory Opposite Simplicial

universe v u

namespace SSet

variable {K L : SSet.{u}}

/-- A simplicial set covered by simplicial sets of dimension less than `d` has dimension less than
`d`. -/
lemma hasDimensionLT_of_jointly_surjective {ι : Type v} {X : ι → SSet.{u}} {d : ℕ}
    (hX : ∀ i, (X i).HasDimensionLT d) (f : ∀ i, X i ⟶ K)
    (hf : ∀ ⦃n : ℕ⦄ (y : K _⦋n⦌), ∃ i x, (f i).app _ x = y) : K.HasDimensionLT d where
  degenerate_eq_top n hn := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨i, x, rfl⟩ := hf y
    refine degenerate_le_preimage (f i) n ?_
    rw [(X i).degenerate_eq_univ_of_hasDimensionLT d n hn]
    exact Set.mem_univ x

/-- The opposite of a simplicial set has the same dimension. -/
lemma hasDimensionLT_op_iff {d : ℕ} : K.op.HasDimensionLT d ↔ K.HasDimensionLT d := by
  refine ⟨fun h ↦ ⟨fun n hn ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩,
    fun h ↦ ⟨fun n hn ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩⟩
  · rw [← (opObjEquiv (X := K)).apply_symm_apply x, opObjEquiv_mem_degenerate_iff,
      K.op.degenerate_eq_univ_of_hasDimensionLT d n hn]
    exact Set.mem_univ _
  · rw [← opObjEquiv_mem_degenerate_iff, K.degenerate_eq_univ_of_hasDimensionLT d n hn]
    exact Set.mem_univ _

/-- The join `K ⋆ L` is covered by `L` and the joins `Δ[n] ⋆ L` for the nondegenerate simplices of
`K`. -/
private lemma hasDimensionLT_join_aux {a d : ℕ} [K.HasDimensionLT a] [L.HasDimensionLT d]
    (h : ∀ n < a, (join (Δ[n] : SSet.{u}) L).HasDimensionLT d) :
    (join K L).HasDimensionLT d := by
  let Z : Option {x : K.N // x.dim < a} → Over (join K L)
    | none => Over.mk (join.inr K L)
    | some x => Over.mk (join.map (yonedaEquiv.symm x.val.simplex) (𝟙 L))
  refine hasDimensionLT_of_jointly_surjective (X := fun i ↦ (Z i).left)
    (by rintro (_ | x); exacts [‹L.HasDimensionLT d›, h _ x.property]) (fun i ↦ (Z i).hom)
    fun m y ↦ ?_
  obtain ⟨l, hl⟩ | ⟨t, g, hg⟩ :=
    join.exists_eq_comp_inr_or_exists_eq_comp_map (yonedaEquiv.symm y)
  · refine ⟨none, yonedaEquiv l, ?_⟩
    change (join.inr K L).app _ (yonedaEquiv l) = y
    rw [← yonedaEquiv_comp, ← hl, Equiv.apply_symm_apply]
  · obtain ⟨k, σ, _, x, hx⟩ := K.exists_nonDegenerate (yonedaEquiv g)
    have hg' : stdSimplex.map σ ≫ yonedaEquiv.symm x.val = g := by
      rw [← yonedaEquiv.symm_apply_apply g, hx]
      exact (yonedaEquiv_symm_naturality_left σ x.val)
    have hy : (join.map (yonedaEquiv.symm x.val) (𝟙 L)).app _
        (yonedaEquiv (t ≫ join.map (stdSimplex.map σ) (𝟙 L))) = y := by
      rw [← yonedaEquiv_comp, Category.assoc, ← join.map_comp, Category.comp_id, hg', ← hg,
        Equiv.apply_symm_apply]
    exact ⟨some ⟨N.mk x.val x.property, K.dim_lt_of_nonDegenerate x a⟩, _, hy⟩

/-- **The dimension of a join.** -/
theorem hasDimensionLT_join (a b : ℕ) [K.HasDimensionLT a] [L.HasDimensionLT b] :
    (join K L).HasDimensionLT (a + b) := by
  -- The join of a simplicial set with a simplex.
  have h {T : SSet.{u}} {c d m : ℕ} (hm : m < d) [T.HasDimensionLT c] :
      (join T (Δ[m] : SSet.{u})).HasDimensionLT (c + d) := by
    have : (Δ[m] : SSet.{u}).HasDimensionLT (c + d) := hasDimensionLT_of_le _ (m + 1) _
    refine hasDimensionLT_join_aux (a := c) fun n hn ↦ ?_
    rw [hasDimensionLT_iff_of_iso (join.stdSimplexIso n m)]
    exact hasDimensionLT_of_le _ (n + m + 1 + 1) _
  have : L.HasDimensionLT (a + b) := hasDimensionLT_of_le _ b _
  refine hasDimensionLT_join_aux (a := a) fun n hn ↦ ?_
  rw [← hasDimensionLT_op_iff, hasDimensionLT_iff_of_iso (join.opIso _ _)]
  let e := stdSimplex.opIso.{u} ⦋n⦌
  let e' : join L.op (stdSimplex.obj ⦋n⦌).op ≅ join L.op Δ[n] :=
    ⟨join.map (𝟙 _) e.hom, join.map (𝟙 _) e.inv, by simp [← join.map_comp],
      by simp [← join.map_comp]⟩
  have : L.op.HasDimensionLT b := hasDimensionLT_op_iff.2 ‹_›
  exact (hasDimensionLT_iff_of_iso e' _).2 (Nat.add_comm a b ▸ h hn)

end SSet
