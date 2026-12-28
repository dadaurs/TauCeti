/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Trivial fibrations from coherent paths

Restriction along an anodyne extension between Kan complexes is a trivial fibration
on functor quasicategories. In particular, either endpoint evaluation from the coherent
paths in a quasicategory has the right lifting property against every monomorphism.
-/

public section

universe u

open CategoryTheory Limits MonoidalClosed MorphismProperty Simplicial
open SSet.modelCategoryQuillen

namespace SSet

variable {A B X : SSet.{u}}

/-- Restriction to a weakly equivalent subcomplex of a Kan complex, itself Kan, is a
trivial fibration on functors into any quasicategory. -/
theorem rlp_pre_app_of_anodyne_kan [KanComplex A] [KanComplex B] {i : A ⟶ B}
    (hi : anodyneExtensions i) (X : SSet.{u}) [Quasicategory X] :
    (monomorphisms SSet.{u}).rlp ((pre i).app X) := by
  intro K L j (_ : Mono j)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p := (pre j).app X
  let f := ihomSwapEquiv A L X b
  let g := ihomSwapEquiv B K X a
  have h : f ≫ p = i ≫ g := by
    exact (ihomSwapEquiv_comp j b).symm.trans
      ((congrArg (ihomSwapEquiv A K X) sq.w).symm.trans (ihomSwapEquiv_comp_pre_app i a))
  have := hi _ (HomotopicalAlgebra.mem_fibrations (core.map p))
  have t : CommSq (Subcomplex.lift f (range_le_core_of_kanComplex f)) i (core.map p)
      (Subcomplex.lift g (range_le_core_of_kanComplex g)) :=
    ⟨by rw [← cancel_mono ((ihom K).obj X).core.ι, Category.assoc, core.map_ι,
      Subcomplex.lift_ι_assoc, h, Category.assoc, Subcomplex.lift_ι]⟩
  let l := t.lift ≫ ((ihom L).obj X).core.ι
  refine ⟨⟨{ l := (ihomSwapEquiv B L X).symm l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (ihomSwapEquiv B K X).injective
    rw [ihomSwapEquiv_comp, Equiv.apply_symm_apply]
    change l ≫ p = g
    unfold l
    rw [Category.assoc, ← core.map_ι, ← Category.assoc,
      t.fac_right, Subcomplex.lift_ι]
  · apply (ihomSwapEquiv A L X).injective
    rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply]
    change i ≫ l = f
    unfold l
    rw [← Category.assoc, t.fac_left, Subcomplex.lift_ι]

/-- Evaluation at a vertex whose inclusion in a Kan complex is anodyne. -/
theorem rlp_evalAt_of_anodyne_kan [KanComplex A] {x : A _⦋0⦌}
    (h : anodyneExtensions (yonedaEquiv.symm x)) (X : SSet.{u}) [Quasicategory X] :
    (monomorphisms SSet.{u}).rlp (evalAt x X) := by
  have := kanComplex_of_isTerminal stdSimplex.isTerminalObj₀.{u}
  have h' := (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (rlp_pre_app_of_anodyne_kan h X) (rlp_of_isIso _ (evalAt (yonedaEquiv (𝟙 Δ[0])) X))
  rw [pre_app_comp_evalAt, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply] at h'
  exact h'

namespace coherentIso

/-- Evaluation at the target of a coherent isomorphism is a trivial fibration. -/
theorem rlp_target (X : SSet.{u}) [Quasicategory X] :
    (monomorphisms SSet.{u}).rlp (evalAt x₁ X) := by
  have h := anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ 0)
    anodyneExtensions_edgeInclusion.{u}
  have e : (stdSimplex.δ 0 ≫ edgeInclusion.{u}) = yonedaEquiv.symm x₁ := by
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_edgeInclusion, hom.tgt_eq,
      Equiv.apply_symm_apply]
  exact rlp_evalAt_of_anodyne_kan (e ▸ h) X

/-- Evaluation at the source of a coherent isomorphism is a trivial fibration. -/
theorem rlp_source (X : SSet.{u}) [Quasicategory X] :
    (monomorphisms SSet.{u}).rlp (evalAt x₀ X) := by
  have h := anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ 1)
    anodyneExtensions_edgeInclusion.{u}
  have e : (stdSimplex.δ 1 ≫ edgeInclusion.{u}) = yonedaEquiv.symm x₀ := by
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_edgeInclusion, hom.src_eq,
      Equiv.apply_symm_apply]
  exact rlp_evalAt_of_anodyne_kan (e ▸ h) X

end coherentIso

end SSet
