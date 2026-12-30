/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Colimits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryCompact
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit

/-!
# Presentability of the source of a monadic functor

Let `κ` be an uncountable regular cardinal, `C` a `κ`-accessible quasicategory with small colimits
and `F ⊣ G` an adjunction such that `G : D ⟶ C` satisfies the Barr–Beck condition and the
endofunctor `F ≫ G` preserves small colimits. If `D` is locally small, then `D` has small colimits,
`G` preserves them, and `D` is `κ`-accessible. The objects `F c`, for `c` a `κ`-compact object of
`C`, are `κ`-compact, and generate the `κ`-compact objects of `D` under `κ`-small colimits.

## Main results

* `CategoryTheory.Bicategory.Adjunction.hasColimitsOfSize_of_isBarrBeck`
* `CategoryTheory.Bicategory.Adjunction.preservesColimitsOfSize_of_isBarrBeck`
* `CategoryTheory.Bicategory.Adjunction.isCardinalAccessible_of_isEquivalence_of_map`: the case of a
  conservative right adjoint which preserves `κ`-filtered colimits.
* `CategoryTheory.Bicategory.Adjunction.isCardinalAccessible_of_isBarrBeck`

## References

* J. Lurie, *Higher Algebra*, Corollaries 4.2.3.5 and 4.2.3.7.
-/

public section

universe w v u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet SSet.QCat SSet.HomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

section

variable {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}

private lemma exists_isColimitCocone (adj : Bicategory.Adjunction F G) (hG : IsBarrBeck G.hom)
    [HasColimitsOfSize.{w, u} C.obj] [hT : PreservesColimitsOfSize.{w, u} (F.hom ≫ G.hom)]
    {K : SSet.{w}} (p : SSet.uliftFunctor.{u}.obj K ⟶ D.obj) :
    ∃ φ : join (SSet.uliftFunctor.{u}.obj K) Δ[0] ⟶ D.obj, join.inl _ _ ≫ φ = p ∧
      IsColimitCocone φ ∧ IsColimitCocone (φ ≫ G.hom) := by
  refine adj.exists_isColimitCocone_of_isBarrBeck_of_forall hG (fun ψ hψ ↦ ?_) p
    ((exists_isColimitCocone_iff _).2 (HasColimitsOfSize.exists_isColimit _))
  have key {f : SSet.uliftFunctor.{u}.obj K ⟶ C.obj} (c : (coslice f) _⦋0⦌)
      (hc : IsColimitCocone (coslice.objEquiv c).val) :
      IsColimitCocone ((coslice.objEquiv c).val ≫ F.hom ≫ G.hom) :=
    (isColimitCocone_comp_iff c _ (Category.id_comp _)).2
      (PreservesColimitsOfSize.isColimit_map _ ((isColimitCocone_iff c).1 hc))
  have hψ' := key (coslice.objEquiv.symm ⟨ψ, rfl⟩) (by rwa [Equiv.apply_symm_apply])
  rwa [Equiv.apply_symm_apply] at hψ'

/-- The source of a monadic functor has small colimits if the target has them and the monad
preserves them. -/
theorem hasColimitsOfSize_of_isBarrBeck (adj : Bicategory.Adjunction F G) (hG : IsBarrBeck G.hom)
    [HasColimitsOfSize.{w, u} C.obj] [PreservesColimitsOfSize.{w, u} (F.hom ≫ G.hom)] :
    HasColimitsOfSize.{w, u} D.obj where
  exists_isColimit _ p := by
    obtain ⟨φ, h, hφ, -⟩ := adj.exists_isColimitCocone hG p
    exact (exists_isColimitCocone_iff _).1 ⟨φ, h, hφ⟩

/-- A monadic functor preserves small colimits if its target has them and the monad preserves
them. -/
theorem preservesColimitsOfSize_of_isBarrBeck (adj : Bicategory.Adjunction F G)
    (hG : IsBarrBeck G.hom) [HasColimitsOfSize.{w, u} C.obj]
    [PreservesColimitsOfSize.{w, u} (F.hom ≫ G.hom)] : PreservesColimitsOfSize.{w, u} G.hom where
  isColimit_map _ p _ h c hc := by
    obtain ⟨φ, h₁, hφ, h₂⟩ := adj.exists_isColimitCocone hG p
    exact (isColimitCocone_comp_iff c _ h).1 (hφ.comp_of_comp ((isColimitCocone_iff c).2 hc)
      (h₁.trans (coslice.objEquiv c).property.symm) h₂)

end

variable {κ : Cardinal.{w}} {C D : QCat.{max (w + 1) v}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Accessibility of the source of a conservative right adjoint.** Let `F ⊣ G` be an adjunction
such that `G : D ⟶ C` is conservative and preserves `κ`-filtered colimits. If `C` is `κ`-accessible
and `D` is locally small with small colimits, then `D` is `κ`-accessible. A property of the objects
`F c`, for `c` a `κ`-compact object of `C`, which is closed under `κ`-small colimits holds for all
`κ`-compact objects of `D`. -/
theorem isCardinalAccessible_of_isEquivalence_of_map (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) (adj : Bicategory.Adjunction F G)
    (hG : ∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y), (e.map G.hom).IsEquivalence → e.IsEquivalence)
    [IsCardinalAccessible C.obj κ] [HasColimitsOfSize.{w, max (w + 1) v} D.obj]
    [PreservesCardinalFilteredColimits G.hom κ] [IsLocallySmall.{w} D.obj] :
    IsCardinalAccessible D.obj κ ∧
      (∀ c, IsCardinalCompact c κ → IsCardinalCompact (F.hom.app _ c) κ) ∧
      ∀ Q : D.obj _⦋0⦌ → Prop, (∀ c, IsCardinalCompact c κ → Q (F.hom.app _ c)) →
        (∀ x y, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → Q y → Q x) →
        (∀ ⦃K : SSet.{max (w + 1) v}⦄, HasCardinalLT K.N κ → ∀ (p : K ⟶ D.obj)
          (c : (coslice p) _⦋0⦌), (∀ k, Q (p.app _ k)) → coslice.IsColimit p c →
            Q ((coslice.π p).app _ c)) →
        ∀ x, IsCardinalCompact x κ → Q x := by
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, max (w + 1) v} D.obj κ
  have hF (c) (hc : IsCardinalCompact c κ) : IsCardinalCompact (F.hom.app _ c) κ :=
    adj.isCardinalCompact_obj c κ
  obtain ⟨S, _, hS, hS'⟩ :=
    IsCardinalAccessible.exists_isEquivalence_of_isEquivalenceFrom.{w, max (w + 1) v} C.obj κ
  obtain ⟨h₁, h₂⟩ := isCardinalAccessible_of_isCardinalCompact_generators.{w, v} (C := D.obj) hκ hκ'
    ((fun c ↦ F.hom.app _ c) '' S) (by rintro _ ⟨c, hc, rfl⟩; exact hF c (hS c hc)) fun y z e he ↦
      hG e (hS' _ fun c hc ↦
        (Edge.isEquivalenceFrom_iff_of_adjunction adj e c).1 (he _ ⟨c, hc, rfl⟩))
  exact ⟨h₁, hF, fun Q hQ ↦ h₂ Q (by rintro _ ⟨c, hc, rfl⟩; exact hQ c (hS c hc))⟩

/-- **Presentability of the source of a monadic functor.** Let `F ⊣ G` be an adjunction such that
`G` satisfies the Barr–Beck condition and `F ≫ G` preserves small colimits. If `C` is
`κ`-accessible with small colimits and `D` is locally small, then `D` is `κ`-accessible. A property
of the objects `F c`, for `c` a `κ`-compact object of `C`, which is closed under `κ`-small colimits
holds for all `κ`-compact objects of `D`. -/
theorem isCardinalAccessible_of_isBarrBeck (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (adj : Bicategory.Adjunction F G) (hG : IsBarrBeck G.hom)
    [HasColimitsOfSize.{w, max (w + 1) v} C.obj] [IsCardinalAccessible C.obj κ]
    [PreservesColimitsOfSize.{w, max (w + 1) v} (F.hom ≫ G.hom)]
    [IsLocallySmall.{w} D.obj] :
    IsCardinalAccessible D.obj κ ∧
      (∀ c, IsCardinalCompact c κ → IsCardinalCompact (F.hom.app _ c) κ) ∧
      ∀ Q : D.obj _⦋0⦌ → Prop, (∀ c, IsCardinalCompact c κ → Q (F.hom.app _ c)) →
        (∀ x y, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → Q y → Q x) →
        (∀ ⦃K : SSet.{max (w + 1) v}⦄, HasCardinalLT K.N κ → ∀ (p : K ⟶ D.obj)
          (c : (coslice p) _⦋0⦌), (∀ k, Q (p.app _ k)) → coslice.IsColimit p c →
            Q ((coslice.π p).app _ c)) →
        ∀ x, IsCardinalCompact x κ → Q x := by
  have := adj.hasColimitsOfSize_of_isBarrBeck.{w, max (w + 1) v} hG
  have := adj.preservesColimitsOfSize_of_isBarrBeck.{w, max (w + 1) v} hG
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, max (w + 1) v} G.hom κ
  exact adj.isCardinalAccessible_of_isEquivalence_of_map hκ hκ' hG.isEquivalence_of_map

end CategoryTheory.Bicategory.Adjunction
