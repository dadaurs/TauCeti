/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexMonadic
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.DirectedColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSaturatedModel
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.CategoryTheory.Presentable.DirectedFamily

/-!
# The forgetful functor from `Rex_κ` to Cat∞ preserves filtered colimits

Let `κ` be an uncountable regular cardinal. The forgetful functor from the quasicategory of small
quasicategories with `κ`-small colimits to Cat∞ preserves `κ`-filtered colimits
(`SSet.preservesCardinalFilteredColimits_rexForget`). Hence the monad of the free completion under
`κ`-small colimits, whose algebras are the quasicategories with `κ`-small colimits, preserves
`κ`-filtered colimits (`SSet.preservesCardinalFilteredColimits_freeCompletion`).

Every object of `RexCardinal κ` is the colimit of a strict `κ`-directed diagram of `κ`-compact
objects. The underlying strict colimit of quasicategories is a colimit in Cat∞.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 2.9.
* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.11.
-/

public section

open CategoryTheory Limits Simplicial SimplicialNerve

universe w

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- **The forgetful functor from `Rex_κ` to Cat∞ preserves `κ`-filtered colimits.** -/
theorem preservesCardinalFilteredColimits_rexForget (hκ : Cardinal.aleph0 < κ) :
    PreservesCardinalFilteredColimits (rexForget κ) κ := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
  obtain ⟨T, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, w} hκ hK
  obtain ⟨_, hcompact, -⟩ := isCardinalAccessible_rexCardinal_and e hκ hK η hR hη hR'
  have := isCardinalPresentable_shape e hκ hK
  have := ShapeMarked.isCardinalAccessibleCategory κ T
  have := hasColimitsOfSize_catInfty.{w}
  have : HasCardinalFilteredColimits catInfty.{w} κ :=
    HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} _ κ
  refine IsCardinalAccessible.preservesCardinalFilteredColimits_of_forall_exists fun x ↦ ?_
  obtain ⟨⟨N, hN⟩, ⟨i⟩⟩ := exists_iso_saturatedVertex e hκ hK x
  obtain ⟨D, _, _, Φ, c, ⟨hc⟩, hΦ, rfl⟩ := exists_isColimit_of_partialOrder κ N
  have := hR' D
  let G : WithTerminal D ⥤ (saturated e).FullSubcategory :=
    (saturated e).lift (WithTerminal.ofCocone (R.mapCocone c)) fun y ↦ match y with
      | .of d => (hR _).saturated
      | .star => (hR _).saturated
  have hG : IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone (WithTerminal.toCocone G)) :=
    isColimitOfPreserves (R ⋙ Comma.snd _ _) hc
  have := isCardinalFiltered_nerve_asSmall.{w, w + 1} (κ := κ) D
  have := small_nerve_asSmall.{w, w} D
  let V (A : ShapeMarked T) : (saturated e).FullSubcategory := ⟨R.obj A, (hR A).saturated⟩
  let q := nerve.joinWithTerminal (AsSmall.{w + 1} D) ≫
      nerveToSimplicialNerve (liftDiagram e hκ hK G)
  refine ⟨_, ‹_›, ‹_›, q, isColimitCocone_liftDiagram e hκ hK η hR hη hR' G hG, fun k ↦ ?_, ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective k
    have := hΦ (AsSmall.down.obj d)
    have hd : (join.inl _ _ ≫ q).app (.op ⦋0⦌) (nerveEquiv.symm d) =
        saturatedVertex e hκ hK (V (Φ.obj (AsSmall.down.obj d))) := by
      have h : join.inl _ _ ≫ q = nerveMap WithTerminal.incl ≫
          nerveToSimplicialNerve (liftDiagram e hκ hK G) := nerve.inl_joinWithTerminal_assoc _
      rw [h]
      exact nerveToSimplicialNerve_app_vertex (liftDiagram e hκ hK G) (.of d)
    rw [hd]
    exact hcompact _
  · have hstar : yonedaEquiv (join.inr _ _ ≫ q) = saturatedVertex e hκ hK (V c.pt) := by
      rw [nerve.inr_joinWithTerminal_assoc]
      refine (congrArg yonedaEquiv (const_comp _ _)).trans ((yonedaEquiv_const _).trans ?_)
      exact nerveToSimplicialNerve_app_vertex _ _
    have := isIso_saturatedHom_of_cellular e hκ hK (M := ⟨c.pt, hN⟩) (N := V c.pt)
      (ObjectProperty.homMk (η.app c.pt)) (hη _)
    rw [hstar]
    exact ⟨(asIso (saturatedHom e hκ hK (M := ⟨c.pt, hN⟩) (N := V c.pt)
      (ObjectProperty.homMk (η.app c.pt)))).symm ≪≫ i⟩
  · have hQ (j) : Quasicategory ((G ⋙ (saturated e).ι ⋙ Comma.snd _ _).obj j) :=
      (quasicategory_uliftFunctor_obj_iff.{w, w} _).1 (G.obj j).property.quasicategory
    rw [Category.assoc, liftDiagram_comp_rexForget e hκ hK G hQ]
    exact isColimitCocone_catInftyDiagram hκ _ hQ hG

/-- **The monad of the free completion preserves `κ`-filtered colimits.** -/
theorem preservesCardinalFilteredColimits_freeCompletion (hκ : Cardinal.aleph0 < κ) {L}
    (adj : Bicategory.Adjunction L (rexForgetFunctor κ)) :
    PreservesCardinalFilteredColimits (L.hom ≫ rexForget κ) κ := by
  have := preservesCardinalFilteredColimits_rexForget hκ
  have : PreservesCardinalFilteredColimits L.hom κ :=
    adj.leftAdjoint_preservesCardinalFilteredColimits κ
  infer_instance

end SSet
