/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.InterleavedSequence
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Colimits of terminal objects

A colimit of terminal objects of a quasicategory, indexed by a weakly contractible simplicial set,
is terminal (`SSet.IsTerminalVertex.of_isColimit`): the diagram is equivalent to a constant diagram,
which has its value as colimit. In particular this applies to sequences, since the infinite spine is
weakly contractible.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {K X : SSet.{u}}

/-- A colimit of terminal vertices of a quasicategory, indexed by a weakly contractible simplicial
set, is terminal. -/
theorem IsTerminalVertex.of_isColimit [Quasicategory X] [IsWeaklyContractible K] {p : K ⟶ X}
    (hp : ∀ k, X.IsTerminalVertex (p.app _ k)) {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) :
    X.IsTerminalVertex ((coslice.π p).app _ c) := by
  obtain ⟨k⟩ : K.Nonempty := IsWeaklyContractible.nonempty
  obtain ⟨t, ht'⟩ : ∃ t, t = p.app _ k := ⟨_, rfl⟩
  have ht : X.IsTerminalVertex t := ht' ▸ hp k
  -- Extend the diagram to a cocone `φ` with vertex `t`. All its values are terminal.
  have hπ := (isTerminalVertex_iff_rlp_monomorphisms_π t).1 ht
  have := hπ (initial.to K) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to K) (slice.π (yonedaEquiv.symm t)) p :=
    ⟨initial.hom_ext _ _⟩
  let φ := (slice.homEquiv sq.lift).val
  have hφ₀ : join.inl _ _ ≫ φ = p := by
    rw [← sq.fac_right, slice.comp_π]
  have hφ₁ : join.inr _ _ ≫ φ = yonedaEquiv.symm t := (slice.homEquiv sq.lift).property
  have hφ (x : (join K Δ[0]) _⦋0⦌) : X.IsTerminalVertex (φ.app _ x) := by
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := join.exists_eq_inl_or_inr x
    · rw [← NatTrans.comp_app_apply, hφ₀]
      exact hp x
    · rw [← NatTrans.comp_app_apply, hφ₁, yonedaEquiv_symm_zero]
      simpa using ht
  -- So `φ` is equivalent to the constant cocone, which is a colimit cocone.
  have h₁ : ((ihom (join K Δ[0])).obj X).IsTerminalVertex ((ihomObj₀Equiv _ _).symm φ) :=
    isTerminalVertex_of_forall_evalAt fun x ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      exact hφ x
  have h₂ : ((ihom (join K Δ[0])).obj X).IsTerminalVertex
      ((ihomObj₀Equiv _ _).symm (const t)) :=
    isTerminalVertex_of_forall_evalAt fun x ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      simpa using ht
  obtain ⟨e⟩ := h₂.nonempty_edge ((ihomObj₀Equiv _ _).symm φ)
  obtain ⟨I⟩ := h₁.nonempty_invStruct h₂ e
  have hconst : IsColimitCocone (const t : join K Δ[0] ⟶ X) := by
    have h := isColimit_map_of_isTerminal_of_isWeaklyContractible (const t : Δ[0] ⟶ X)
      stdSimplex.isTerminalObj₀ (p := const (yonedaEquiv (𝟙 Δ[0]))) (q := const t)
      (K := K) (by simp) (coslice.objEquiv.symm ⟨const (yonedaEquiv (𝟙 Δ[0])), by simp⟩)
    rw [← isColimitCocone_iff, coslice.objEquiv_map_app_coe] at h
    simpa using h
  have hφc := (isColimitCocone_iff_of_isEquivalence I.isEquivalence).2 hconst
  obtain ⟨i⟩ := ((isColimitCocone_iff c).2 hc).nonempty_iso hφc
    ((coslice.objEquiv c).property.trans hφ₀.symm)
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨i⟩
  rw [coslice.π_app]
  refine (isTerminalVertex_iff_of_isEquivalence e he).2 ?_
  rw [hφ₁, Equiv.apply_symm_apply]
  exact ht

end SSet

namespace SSet.infiniteSpine

/-- The infinite spine is weakly contractible. -/
instance : IsWeaklyContractible infiniteSpine.{u} := by
  have := (leftAnodyneExtensions_le_anodyneExtensions _
    leftAnodyneExtensions_inl_edge_zero.{u}).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ edge 0)).1 inferInstance

end SSet.infiniteSpine

end
