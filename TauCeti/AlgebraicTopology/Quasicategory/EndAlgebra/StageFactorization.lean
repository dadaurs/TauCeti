/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UnderlyingObject
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULiftFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Classification.CompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Classification.PairFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.InitialFactorization
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorSelf
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible

/-!
# Maps to the endomorphism object of the unit in a filtered colimit

Let `C` be a `κ`-presentably symmetric monoidal quasicategory and let `D` be a `κ`-filtered colimit
of algebras `D_k` under `C` in `Pr^L_κ`. For a `κ`-compact object `a` of `C`, each map
`a ⟶ End_D(1)` comes from a map `a ⟶ End_{D_k}(1)` for some `k`. Indeed such a map is a morphism
from the free pair to the pair `(D^κ; f a, 1)` of a small quasicategory with `κ`-small colimits and
two of its objects, and `D^κ` is the colimit of the quasicategories `D_k^κ`.

## Main results

* `SSet.UniversalPresentableFamily.exists_comp_map_leg_eq`: the factorization.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

namespace SSet

open QCat HomotopyCategory PresentableFamily

/-- A version of `SSet.IsCardinalCompact.exists_homMk_comp_homMk_leg_eq_of_leftFibration` for the
image of a colimit cocone under a functor `Ψ` to the total space of the left fibration. -/
private lemma exists_comp_map_leg {J U Y C : SSet.{u}} [U.Quasicategory] [Y.Quasicategory]
    [C.Quasicategory] {κ : Cardinal.{w}} [Fact κ.IsRegular] [Small.{w} (Σ n : ℕ, J _⦋n⦌)]
    [J.IsCardinalFiltered κ] (r : Y ⟶ C) [LeftFibration r] {y₀ b : Y _⦋0⦌}
    (h₀ : Y.IsInitialVertex y₀) (h₀' : IsCardinalCompact (r.app _ y₀) κ)
    (hb : IsCardinalCompact (r.app _ b) κ) (Ψ : U ⟶ Y) {p : J ⟶ U} (c : (coslice p) _⦋0⦌)
    (hc : IsColimitCocone ((coslice.objEquiv c).val ≫ Ψ ≫ r))
    (α : HomotopyCategory.mk b ⟶
      (mapHomotopyCategory Ψ).obj (HomotopyCategory.mk ((coslice.π p).app _ c))) :
    ∃ (j : J _⦋0⦌) (β : HomotopyCategory.mk b ⟶
        (mapHomotopyCategory Ψ).obj (HomotopyCategory.mk (p.app _ j))),
      β ≫ (mapHomotopyCategory Ψ).map (homMk (coslice.leg c j)) = α := by
  let c' : (coslice (p ≫ Ψ)) _⦋0⦌ := (coslice.map (𝟙 J) Ψ (Category.id_comp _)).app _ c
  have hπ : (coslice.π (p ≫ Ψ)).app _ c' = Ψ.app _ ((coslice.π p).app _ c) :=
    coslice.π_app_map_app _ _ _ _
  have hc' : coslice.IsColimit ((p ≫ Ψ) ≫ r)
      ((coslice.map (𝟙 J) r (Category.id_comp _)).app _ c') := by
    refine (isColimitCocone_comp_iff c' r (Category.id_comp _)).1 ?_
    rwa [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, Category.assoc]
  obtain ⟨α, rfl⟩ := homMk_surjective α
  obtain ⟨j, β, hβ⟩ := IsCardinalCompact.exists_homMk_comp_homMk_leg_eq_of_leftFibration (κ := κ) r h₀ hc'
    (.mk α.edge α.src_eq (α.tgt_eq.trans hπ.symm))
  refine ⟨j, homMk β, ?_⟩
  rw [mapHomotopyCategory_map_homMk]
  exact HomotopyCategory.homMk_comp_homMk_eq_of_edge_eq rfl
    (coslice.leg_map_edge Ψ (Category.id_comp _) c j) rfl hβ

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ')

/-- The functor `D ↦ D^κ` on the undercategory of `C` preserves `κ`-filtered colimits. -/
private lemma isColimitCocone_comp_compactUnder (c : S.base _⦋0⦌) {J : SSet.{w + 2}}
    [J.Quasicategory] [Small.{w} (Σ n : ℕ, J _⦋n⦌)] [J.IsCardinalFiltered κ]
    {φ : join J Δ[0] ⟶ uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})}
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ compactUnder κ c S.comparison) := by
  have hq := RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ'
  have : IsWeaklyContractible J := IsCardinalFiltered.isWeaklyContractible hκ'.le
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  let F : (⟨uliftFunctor.{w + 2}.obj S.base, inferInstance⟩ : QCat.{w + 2}) ⟶
      ⟨algebraFunctors (RexTensor.proj.{w, w + 1} κ), inferInstance⟩ :=
    ObjectProperty.homMk (S.comparison ≫ (commAlgebrasIso _).hom)
  have hF : IsCategoricalEquivalence F := by
    let i : (⟨commAlgebras (RexTensor.proj.{w, w + 1} κ), inferInstance⟩ : QCat.{w + 2}) ⟶
        ⟨algebraFunctors (RexTensor.proj.{w, w + 1} κ), inferInstance⟩ :=
      ObjectProperty.homMk (commAlgebrasIso _).hom
    have : IsIso i := ⟨ObjectProperty.homMk (commAlgebrasIso _).inv,
      ObjectProperty.hom_ext _ (commAlgebrasIso _).hom_inv_id,
      ObjectProperty.hom_ext _ (commAlgebrasIso _).inv_hom_id⟩
    exact S.isCategoricalEquivalence_comparison.comp (.of_isIso i)
  obtain ⟨e, he⟩ := comma.exists_iso_uliftFunctor_cosliceModel.{w + 2} (X := S.base) ⟨c⟩
  have := comma.leftFibration_π (𝟙 (uliftFunctor.{w + 2}.obj S.base)) ⟨c⟩
  have : LeftFibration (uliftFunctor.{w + 2}.map (cosliceModelπ S.base c)) :=
    .of_isPullback (IsPullback.of_horiz_isIso (fst := e.hom) (g := 𝟙 _)
      ⟨he.trans (Category.comp_id _).symm⟩)
  have h₁ : IsColimitCocone (φ ≫ uliftFunctor.{w + 2}.map (cosliceModelπ S.base c)) := by
    refine hφ.comp_leftFibration _ ?_
    obtain ⟨ψ, hψ, hψ'⟩ := hq.exists_isColimitCocone_algebraFunctors
      (((join.inl _ _ ≫ φ) ≫ uliftFunctor.{w + 2}.map (cosliceModelπ S.base c)) ≫ F.hom)
    obtain ⟨b, hb, -⟩ := hF.exists_isColimit _ ⟨_, (isColimitCocone_iff_of_eq hψ).1 hψ'⟩
    exact ⟨_, (coslice.objEquiv b).property, (isColimitCocone_iff b).2 hb⟩
  have h₂ := hq.isColimitCocone_comp_forget ((hF.isColimitCocone_comp_iff _).2 h₁)
  exact (isColimitCocone_comp_iff_of_isIso _ (RexTensor.underlyingIso.{w, w + 1} κ).inv).2 h₂

/-- **Maps to the endomorphism object of the unit come from a stage.** Let `D` be the colimit of a
`κ`-filtered diagram `p` of algebras `D_k` under `C`, and let `a` be a `κ`-compact object of `C`.
Every map from `a` to the object underlying `End_D(1)` factors through `End_{D_k}(1)` for some
`k`. -/
theorem exists_comp_map_leg_eq {c : S.base _⦋0⦌} {u : ((S.member c).obj (.mk 0)) _⦋0⦌}
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶
      commAlgebras (Functor.weightedNerve.π (S.member c))}
    (hR : IsEndFunctor S.family.functor c u R) {a : ((S.member c).obj (.mk 1)) _⦋0⦌}
    (ha : IsCardinalCompact a κ) {J : SSet.{w + 2}} [J.Quasicategory]
    [Small.{w} (Σ n : ℕ, J _⦋n⦌)] [J.IsCardinalFiltered κ]
    {p : J ⟶ uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})}
    {d : (coslice p) _⦋0⦌} (hd : coslice.IsColimit p d)
    (f : HomotopyCategory.mk a ⟶ (uliftDown (cosliceModel S.base c : SSet.{w + 1}) ⋙
      mapHomotopyCategory (commAlgebras.underlying R)).obj
        (HomotopyCategory.mk ((coslice.π p).app _ d))) :
    ∃ (j : J _⦋0⦌) (g : HomotopyCategory.mk a ⟶ (uliftDown (cosliceModel S.base c : SSet.{w + 1}) ⋙
      mapHomotopyCategory (commAlgebras.underlying R)).obj (HomotopyCategory.mk (p.app _ j))),
        g ≫ (uliftDown (cosliceModel S.base c : SSet.{w + 1}) ⋙
          mapHomotopyCategory (commAlgebras.underlying R)).map (homMk (coslice.leg d j)) = f := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hS := S.preservesCompactObjects
  obtain ⟨Y, _, r, _, y₀, b, h₀, hy₀, hb, hY⟩ := exists_rexPairs.{w + 1, w} (κ := κ) hκ'
  obtain ⟨C⟩ := hY (compactPairs hS (sourcePoint c hS a ha) (unitPoint c hS u))
  obtain ⟨Ψ, hΨ, hΨ'⟩ := S.isClassifiedBy.exists_pairFunctor hS C
  obtain ⟨H⟩ := hR.exists_homCorrespondence c hS a ha C hΨ
  have hc : IsColimitCocone ((coslice.objEquiv d).val ≫ Ψ ≫ r) :=
    (hΨ'.comp_left _).isColimitCocone_iff.2
      (S.isColimitCocone_comp_compactUnder c ((isColimitCocone_iff d).2 hd))
  exact H.exists_comp_eq (fun j ↦ homMk (coslice.leg d j))
    (exists_comp_map_leg r h₀ hy₀ hb Ψ d hc) f

end UniversalPresentableFamily

end SSet
