/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
public import TauCeti.AlgebraicTopology.SimplicialNerve.Colimit

/-!
# Coproducts of small quasicategories with `κ`-small colimits

Let `κ` be an uncountable cardinal. We show that the quasicategory `RexCardinal κ` of small
quasicategories with `κ`-small colimits has small coproducts.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalClosed Limits MorphismProperty
  Simplicial

universe w u

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}}

private lemma hasColimitsOfShape_discrete (I : Type*) [Small.{w} I] :
    HasColimitsOfShape (Discrete I) SSet.{w} :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} I).symm)

private lemma preservesColimitsOfShape_uliftFunctor_discrete (I : Type*) [Small.{w} I] :
    PreservesColimitsOfShape (Discrete I) SSet.uliftFunctor.{u, w} :=
  have : PreservesColimitsOfShape (Discrete (Shrink.{w} I)) SSet.uliftFunctor.{u, w} :=
    inferInstanceAs (PreservesColimitsOfShape _
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type w) (Type max w u)).obj
        CategoryTheory.uliftFunctor.{u, w}))
  preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{w} I).symm) _

private lemma hasLimitsOfShape_widePullbackShape (I : Type*) [Small.{w} I] :
    HasLimitsOfShape (WidePullbackShape I) SSet.{w} :=
  hasLimitsOfShape_of_equivalence
    (WidePullbackShape.equivalenceOfEquiv (Shrink.{w} I) (equivShrink.{w} I)).symm

/-- Coproducts in `RexCardinal κ` of a small family of small quasicategories. -/
private theorem exists_isColimit_rexSigma (hκ : Cardinal.aleph0 < κ)
    {I : Type (max w u + 1)} [Small.{w} I] (X : I → SSet.{w})
    [∀ i, Quasicategory (uliftFunctor.{u, w}.obj (X i))]
    (hX : ∀ i, IsRexObject κ ⟨uliftFunctor.{u, w}.obj (X i), inferInstance⟩)
    {p : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶ RexCardinal.{w, max w u} κ}
    (hp : ∀ i, Sigma.ι _ i ≫ p = SSet.yonedaEquiv.symm
      ((vertexEquiv _).symm (rexMk _ (hX i)))) :
    ∃ c, coslice.IsColimit p c := by
  have := hasColimitsOfShape_discrete.{w} I
  have := preservesColimitsOfShape_uliftFunctor_discrete.{w, u} I
  have : Small.{max w u} I := small_lift.{_, max w u, w} I
  have := hasLimitsOfShape_widePullbackShape.{max w u} I
  let a (i : I) : uliftFunctor.{u, w}.obj (X i) ⟶ uliftFunctor.{u, w}.obj (∐ X) :=
    uliftFunctor.{u, w}.map (Sigma.ι X i)
  let ha : IsColimit (Cofan.mk _ a) :=
    isColimitCofanMkObjOfIsColimit uliftFunctor.{u, w} X _ (coproductIsCoproduct X)
  obtain ⟨B, hB, f, H⟩ := exists_rexPresentation hκ _ hX (∐ X) a fun n x ↦ by
    obtain ⟨⟨i⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj n) ha) x
    exact ⟨i, y, hy⟩
  refine exists_isColimit_sigma (S := rexMk B hB) f (fun Y S T i hi ↦ ⟨fun {t b} sq ↦ ?_⟩) hp
  have : Mono i := hi
  obtain ⟨Y, hY⟩ : ∃ (Y' : QCat.{max w u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  obtain ⟨hY, rfl⟩ := hY
  let u (j : I) : T ⟶ sHom (rexMk _ (hX j)) (rexMk Y hY) := b ≫ WidePullback.π _ j
  obtain ⟨l, hl₁, hl₂⟩ := H hY i u
    (Cofan.IsColimit.desc ha fun j ↦ ihomSwapEquiv _ T Y.obj (u j ≫ rexι (hX j) hY)) t
    (fun j ↦ Cofan.IsColimit.fac ha _ j) (fun j ↦ by
      rw [← reassoc_of% sq.w, WidePullback.lift_π])
  exact ⟨⟨l, hl₁, WidePullback.hom_ext _ _ _ (fun j ↦ by
    rw [Category.assoc, WidePullback.lift_π]
    exact hl₂ j) (SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩⟩

end SSet
