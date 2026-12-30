/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.UnderDiagram
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.Monad.AlgebraColimits
import TauCeti.AlgebraicTopology.Quasicategory.Monad.FreeAlgebra

/-!
# Colimits in the source of a monadic functor

Let `F ⊣ G` be an adjunction of quasicategories such that `G : D ⟶ C` satisfies the Barr–Beck
condition. If the endofunctor `F ≫ G` preserves the colimits of shape `K`, then `G` creates them.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_isColimitCocone_of_isBarrBeck_of_forall`.

## References

* J. Lurie, *Higher Algebra*, Corollary 4.2.3.5 and Theorem 4.7.3.5.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet SSet.QCat

namespace SSet.CoherentMonad

/-- If a monad preserves the colimits of some shape, then so do its powers. -/
lemma isColimitCocone_comp_pow {X : SSet.{u}} (T : CoherentMonad X) {K : SSet.{u}}
    (hT : ∀ ψ : join K Δ[0] ⟶ X, IsColimitCocone ψ → IsColimitCocone (ψ ≫ T.endofunctor))
    (c : ℕ) {ψ : join K Δ[0] ⟶ X} (hψ : IsColimitCocone ψ) : IsColimitCocone (ψ ≫ T.pow c) := by
  induction c generalizing ψ with
  | zero => rwa [pow_zero, Category.comp_id]
  | succ c ih =>
    rw [pow_add, ← Category.assoc]
    exact ih (hT ψ hψ)

end SSet.CoherentMonad

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Creation of colimits by a monadic functor.** Let `F ⊣ G` be an adjunction such that `G`
satisfies the Barr–Beck condition and such that `F ≫ G` preserves the colimits of shape `K`. If the
image of a diagram `p` of this shape under `G` has a colimit, then `p` has a colimit, and `G`
preserves it. -/
theorem exists_isColimitCocone_of_isBarrBeck_of_forall (adj : Bicategory.Adjunction F G)
    (hG : IsBarrBeck G.hom) {K : SSet.{u}}
    (hT : ∀ ψ : join K Δ[0] ⟶ C.obj, IsColimitCocone ψ →
      IsColimitCocone (ψ ≫ F.hom ≫ G.hom))
    (p : K ⟶ D.obj)
    (hp : ∃ ψ : join K Δ[0] ⟶ C.obj, join.inl _ _ ≫ ψ = p ≫ G.hom ∧ IsColimitCocone ψ) :
    ∃ φ : join K Δ[0] ⟶ D.obj, join.inl _ _ ≫ φ = p ∧ IsColimitCocone φ ∧
      IsColimitCocone (φ ≫ G.hom) := by
  obtain ⟨T, H, hT', hH, -, h⟩ := adj.exists_coherentMonad_isCategoricalEquivalence_iff
  have hK := h.2 hG
  obtain ⟨ψ, hψ, hψc⟩ := hp
  obtain ⟨φ', h₁, h₂, h₃⟩ := CoherentMonad.algebras.exists_isColimitCocone_of_forall_pow
    (p ≫ H.hom) ψ (by rw [hψ, Category.assoc, hH]) fun c ↦
      T.isColimitCocone_comp_pow (by rwa [hT']) c hψc
  obtain ⟨d, hd, hd'⟩ := hK.exists_isColimit p ((exists_isColimitCocone_iff _).1 ⟨φ', h₁, h₃⟩)
  have hd₂ : IsColimitCocone ((coslice.objEquiv d).val ≫ H.hom) :=
    (isColimitCocone_comp_iff d H.hom _).2 hd'
  refine ⟨_, (coslice.objEquiv d).property, (isColimitCocone_iff d).2 hd, ?_⟩
  rw [← hH, ← Category.assoc]
  exact h₃.comp_of_comp hd₂ (by rw [h₁, ← Category.assoc, (coslice.objEquiv d).property])
    (h₂ ▸ hψc)

end CategoryTheory.Bicategory.Adjunction
