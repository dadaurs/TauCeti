/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Stable.TrivialFibration

/-!
# Categorical equivalences as spans of trivial fibrations

A categorical equivalence `f : X ⟶ Y` of quasicategories gives a quasicategory `P` with trivial
fibrations to `X` and to `Y`: the path fibration of `f`. Hence each property of quasicategories
which is invariant under trivial fibrations is invariant under categorical equivalences. We apply
this to stability.

## Main results

* `SSet.QCat.IsCategoricalEquivalence.exists_rlp_span`
* `SSet.QCat.IsCategoricalEquivalence.isStable_iff`

## References

* A. Joyal, *The theory of quasi-categories and its applications*, 2008.
* J. Lurie, *Higher Algebra*, §1.1.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite Simplicial

namespace SSet.QCat.IsCategoricalEquivalence

variable {X Y : QCat.{u}} {f : X ⟶ Y}

/-- **A categorical equivalence gives a span of trivial fibrations.** -/
theorem exists_rlp_span (hf : IsCategoricalEquivalence f) : ∃ (P : QCat.{u}) (p : P ⟶ X)
    (q : P ⟶ Y), (monomorphisms SSet.{u}).rlp p.hom ∧ (monomorphisms SSet.{u}).rlp q.hom := by
  have := quasicategory_of_innerFibration (pathTarget f.hom)
  let P : QCat.{u} := ⟨pullback f.hom (isomSource Y.obj), this⟩
  let p : P ⟶ X := ObjectProperty.homMk (pullback.fst _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (pathTarget f.hom)
  have hp : (monomorphisms SSet.{u}).rlp p.hom :=
    MorphismProperty.pullback_fst _ _ (isom.rlp_evalAt (C := Y.obj) 0)
  let c : Y.obj ⟶ isom Y.obj := Subcomplex.lift _ (isom.range_constMaps_le (C := Y.obj))
  have hc₀ : c ≫ isomSource Y.obj = 𝟙 _ := by simp [c]
  have hc₁ : c ≫ isomTarget Y.obj = 𝟙 _ := by simp [c]
  let s : X ⟶ P := ObjectProperty.homMk (pullback.lift (𝟙 _) (f.hom ≫ c) (by
    rw [Category.assoc, hc₀, Category.comp_id, Category.id_comp]))
  have hsp : s ≫ p = 𝟙 X := by
    ext1
    exact pullback.lift_fst _ _ _
  have hsq : s ≫ q = f := by
    ext1
    exact (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans ((congrArg _ hc₁).trans (Category.comp_id _)))
  have hs : IsCategoricalEquivalence s :=
    .of_comp_right (g := p) (.of_rlp_monomorphisms hp) (hsp ▸ .id X)
  have hq : IsCategoricalEquivalence q := .of_comp_left hs (hsq ▸ hf)
  refine ⟨P, p, q, hp, rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map
    (pathTarget f.hom)
    hq.isWeakHomotopyEquivalence_rightMappingSpace_map fun y ↦ ?_⟩
  obtain ⟨x, e, he⟩ := hf.exists_isEquivalence y
  -- The equivalence `e`, as a vertex of `isom Y`, gives a vertex of the path fibration over `y`.
  let w : (isom Y.obj : SSet.{u}) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ Y.obj).symm (yonedaEquiv.symm e.edge), by
      rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply]
      have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
        ext i
        fin_cases i <;> rfl
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
      rw [Edge.mk'_edge, h, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
  have hw₀ : (isomSource Y.obj).app _ w = f.hom.app _ x :=
    (evalAt_app_ihomObj₀Equiv_symm _ _).trans e.yonedaEquiv_symm_edge_app_zero
  have hw₁ : (isomTarget Y.obj).app _ w = y :=
    (evalAt_app_ihomObj₀Equiv_symm _ _).trans e.yonedaEquiv_symm_edge_app_one
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm w) (by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hw₀])), ?_⟩
  rw [← yonedaEquiv_comp, pullback.lift_snd_assoc, yonedaEquiv_symm_comp, hw₁,
    Equiv.apply_symm_apply]

/-- **Stability is invariant under categorical equivalences.** -/
theorem isStable_iff (hf : IsCategoricalEquivalence f) : X.obj.IsStable ↔ Y.obj.IsStable := by
  obtain ⟨P, p, q, hp, hq⟩ := hf.exists_rlp_span
  exact (isStable_iff_of_rlp hp).symm.trans (isStable_iff_of_rlp hq)

end SSet.QCat.IsCategoricalEquivalence
