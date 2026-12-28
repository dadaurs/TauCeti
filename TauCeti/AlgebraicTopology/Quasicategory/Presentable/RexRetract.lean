/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentedFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Retract
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence
import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms

/-!
# Functors out of a compact object of `Rex_κ`

Let `κ` be an uncountable regular cardinal, let `A` be a `κ`-compact object of the quasicategory
`RexCardinal κ` of small idempotent complete quasicategories with `κ`-small colimits, and let `D` be
a `κ`-accessible quasicategory with small colimits. We prove that the quasicategory of functors
`A ⟶ D` that preserve `κ`-small colimits is `κ`-accessible, and that its `κ`-compact objects are the
functors with `κ`-compact values.

Indeed `A` is a retract in the homotopy category of a quasicategory `M` which is presented by
`κ`-small data. For `M` the statement is
`SSet.IsColimitPresentation.isCardinalAccessible_rexFunctors`, and it passes to retracts.

## Main results

* `SSet.IsRexObject.isCardinalAccessible_rexFunctors`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Proposition 3.8.
-/

public section

open CategoryTheory MonoidalClosed Limits Simplicial SimplicialNerve

universe w u

namespace SSet

open HomotopyCategory

section Retract

variable {κ : Cardinal.{w}}

/-- Functors that preserve `κ`-small colimits are equivalences up to homotopy if their class in the
homotopy category of `RexCardinal κ` is an identity. -/
private lemma isCategoricalEquivalence_of_homMk_eq_id {A : QCat.{u}}
    (hA : IsRexObject.{w, u} κ A) (F : A ⟶ A) (hF : PreservesCardinalSmallColimits F.hom κ)
    (h : homMk (edgeMk (rexHom hA hA F hF)) = 𝟙 _) : QCat.IsCategoricalEquivalence F := by
  have hid : PreservesCardinalSmallColimits (𝟙 A : A ⟶ A).hom κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (𝟙 A.obj) κ)
  have h' : homMk (edgeMk (rexHom hA hA (𝟙 A) hid)) = homMk (edgeMk (rexHom hA hA F hF)) :=
    (homMk_edgeMk_id _).trans h.symm
  obtain ⟨e⟩ := homMk_edgeMk_eq_iff.1 h'
  let e' := (e.map (rexι hA hA)).ofEq (rexι_app_homEquiv' hA hA (𝟙 A) hid)
    (rexι_app_homEquiv' hA hA F hF)
  have he : (e.map (rexι hA hA)).IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq
    (e := Edge.mk' ((rexι hA hA).app _ e.edge)) (e' := e.map (rexι hA hA)) rfl).1
      (isEquivalence_rexι hA hA e.edge)
  have he' : e'.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 he
  exact (QCat.IsCategoricalEquivalence.id A).of_isEquivalence e' he'

/-- A retract in the homotopy category of `RexCardinal κ` is a retract up to equivalence of
quasicategories. -/
private lemma exists_functors_of_retract {A B : QCat.{u}} (hA : IsRexObject.{w, u} κ A)
    (hB : IsRexObject.{w, u} κ B) (r : Retract
      (mk ((vertexEquiv _).symm (rexMk A hA) : RexCardinal.{w, u} κ _⦋0⦌))
      (mk ((vertexEquiv _).symm (rexMk B hB) : RexCardinal.{w, u} κ _⦋0⦌))) :
    ∃ (F : A ⟶ B) (G : B ⟶ A), PreservesCardinalSmallColimits F.hom κ ∧
      PreservesCardinalSmallColimits G.hom κ ∧ QCat.IsCategoricalEquivalence (F ≫ G) := by
  obtain ⟨e, he⟩ := homMk_surjective r.i
  obtain ⟨f, hf⟩ := homMk_surjective r.r
  obtain ⟨F, hF, rfl⟩ := exists_edgeMk_rexHom_eq hA hB e
  obtain ⟨G, hG, rfl⟩ := exists_edgeMk_rexHom_eq hB hA f
  refine ⟨F, G, hF, hG, isCategoricalEquivalence_of_homMk_eq_id hA (F ≫ G)
    (PreservesCardinalSmallColimits.comp F.hom G.hom) ?_⟩
  exact (homMk_edgeMk_comp (rexHom hA hB F hF) (rexHom hB hA G hG)).symm.trans
    ((congrArg₂ (· ≫ ·) he hf).trans r.retract)

end Retract

section RexFunctors

/-- Restriction along a functor that preserves `κ`-small colimits preserves small colimits. -/
private lemma preservesColimitsOfSize_restrict {κ : Cardinal.{w}} {S S' D : SSet.{w + 1}}
    [Quasicategory D] [HasColimitsOfSize.{w, w + 1} D] (f : S' ⟶ S)
    [PreservesCardinalSmallColimits f κ] :
    PreservesColimitsOfSize.{w, w + 1} (rexFunctors.restrict (κ := κ) D f) where
  isColimit_map K p q h c hc := by
    have : Small.{w} (uliftFunctor.{w + 1}.obj K).N :=
      have := small_sigma_uliftFunctor.{w, w, w + 1} K
      small_of_injective (f := fun x : (uliftFunctor.{w + 1}.obj K).N ↦
        (⟨x.dim, x.simplex⟩ : Σ n : ℕ, (uliftFunctor.{w + 1}.obj K) _⦋n⦌)) fun x y h ↦
          (N.ext_iff _ _).2 (congrArg (fun z : Σ n : ℕ, _ _⦋n⦌ ↦ SSet.S.mk z.2) h)
    obtain ⟨μ, -, hK⟩ := HasCardinalLT.exists_regular_cardinal.{w}
      (Shrink.{w} (uliftFunctor.{w + 1}.obj K).N)
    have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D μ
    exact PreservesCardinalSmallColimits.isColimit_map (f := rexFunctors.restrict (κ := κ) D f) μ
      ((hasCardinalLT_iff_of_equiv (equivShrink _) μ).2 hK) h hc

/-- Functors out of an object of `RexCardinal κ` to a locally small quasicategory form a locally
small quasicategory. -/
private lemma isLocallySmall_rexFunctors {κ : Cardinal.{w}} {A : QCat.{w + 1}}
    (hA : IsRexObject.{w, w + 1} κ A) (D : SSet.{w + 1}) [Quasicategory D] [IsLocallySmall.{w} D] :
    IsLocallySmall.{w} (rexFunctors κ A.obj D : SSet) := by
  obtain ⟨L, _, f, hf, -⟩ := IsRexObject.exists_small_model.{w, w + 1} hA
  have : Small.{w} (Σ n : ℕ, (uliftFunctor.{w + 1}.obj L) _⦋n⦌) :=
    small_sigma_uliftFunctor.{w, w, w + 1} L
  have := isLocallySmall_ihom.{w, w + 1} (uliftFunctor.{w + 1}.obj L) D
  have : IsLocallySmall.{w} ((ihom A.obj).obj D) := ⟨fun x y ↦ by
    have : IsWeakHomotopyEquivalence (rightMappingSpace.map x y ((pre f.hom).app D)) :=
      ((QCat.isCategoricalEquivalence_iff _).1 (hf.pre_app D)).1 x y
    exact (TauCeti.hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
      (rightMappingSpace.map x y ((pre f.hom).app D))).2 (IsLocallySmall.hasSmallSpaceModel _ _)⟩
  exact isLocallySmall_fullEnhancedSubcategory.{w} _ _

private lemma evalAt_restrict {κ : Cardinal.{w}} {S S' D : SSet.{u}}
    (f : S' ⟶ S) [PreservesCardinalSmallColimits f κ]
    (F : (rexFunctors κ S D : SSet) _⦋0⦌) (s : S' _⦋0⦌) :
    (evalAt s D).app _ ((rexFunctors.restrict D f).app _ F).val =
      (evalAt (f.app _ s) D).app _ F.val := by
  rw [← pre_app_comp_evalAt, NatTrans.comp_app_apply]
  exact congrArg ((evalAt s D).app _) (congrArg (fun g ↦ g.app _ F) (rexFunctors.restrict_ι f))

private lemma restrict_comp {κ : Cardinal.{w}} {S S' S'' D : SSet.{u}}
    (f : S'' ⟶ S') (g : S' ⟶ S) [PreservesCardinalSmallColimits f κ]
    [PreservesCardinalSmallColimits g κ] [PreservesCardinalSmallColimits (f ≫ g) κ] :
    rexFunctors.restrict (κ := κ) D g ≫ rexFunctors.restrict D f =
      rexFunctors.restrict D (f ≫ g) := by
  rw [← cancel_mono (rexFunctors κ S'' D).ι, Category.assoc, rexFunctors.restrict_ι,
    rexFunctors.restrict_ι_assoc, rexFunctors.restrict_ι, pre_map]
  rfl

/-- **Functors out of a compact object of `Rex_κ`.** Let `κ` be an uncountable regular cardinal, let
`A` be a quasicategory which is a `κ`-compact object of `RexCardinal κ`, and let `D` be a
`κ`-accessible quasicategory with small colimits. Then the quasicategory of functors `A ⟶ D` that
preserve `κ`-small colimits is `κ`-accessible, and its `κ`-compact objects are the functors with
`κ`-compact values. -/
theorem IsRexObject.isCardinalAccessible_rexFunctors {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {A : QCat.{w + 1}} (hA : IsRexObject.{w, w + 1} κ A)
    [Fact κ.IsRegular]
    (hA' : IsCardinalCompact (CatInftyΔ.vertex _ _ A hA : RexCardinal.{w, w + 1} κ _⦋0⦌) κ)
    (D : SSet.{w + 1}) [Quasicategory D] [HasColimitsOfSize.{w, w + 1} D]
    [IsCardinalAccessible D κ] :
    IsCardinalAccessible (rexFunctors κ A.obj D : SSet) κ ∧
      ∀ F : (rexFunctors κ A.obj D : SSet) _⦋0⦌,
        IsCardinalCompact F κ ↔ ∀ a, IsCardinalCompact ((evalAt a D).app _ F.val) κ := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w + 1} κ
  obtain ⟨T, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, w + 1} hκ' hK
  obtain ⟨X, hX, _, ⟨r⟩⟩ := IsCardinalCompact.exists_retract_saturatedVertex e hκ' hK η hR hη hR'
    (CatInftyΔ.vertex _ _ A hA : RexCardinal.{w, w + 1} κ _⦋0⦌)
  have := isCardinalPresentable_shape e hκ' hK
  obtain ⟨hX₁, hX₂⟩ := (ShapeMarked.isCardinalPresentable_iff hκ' _).1 hX
  let M : (saturated e).FullSubcategory := ⟨R.obj X, (hR X).saturated⟩
  obtain ⟨F, G, hF, hG, hFG⟩ := exists_functors_of_retract hA
    (isRexObject_saturatedQCat hκ' hK M) r
  have hM := (hR X).saturated.isColimitPresentation
    ((ShapeMarked.uliftFunctor.{w, w + 1} e).map (η.app X)) (hη X)
  have : Quasicategory (uliftFunctor.{w + 1}.obj X.right) :=
    (quasicategory_uliftFunctor_obj_iff _).2 inferInstance
  obtain ⟨h₁, h₂⟩ := hM.isCardinalAccessible_rexFunctors hκ hκ' hK
    ((hasCardinalLT_N_uliftFunctor_iff.{w, w, w + 1} hκ' _).2 hX₁)
    ((hasCardinalLT_iff_of_equiv (Equiv.sigmaCongrRight fun i ↦
      ShapeMarked.uliftLabelEquiv e X i) κ).2 hX₂) D
  have := IsCardinalAccessible.isLocallySmall (C := D) (κ := κ)
  have := isLocallySmall_rexFunctors hA D
  have : IsCardinalAccessible (rexFunctors κ (saturatedQCat e M).obj D : SSet) κ := h₁
  have hFG' : PreservesCardinalSmallColimits (F ≫ G).hom κ :=
    PreservesCardinalSmallColimits.comp F.hom G.hom
  let i : (⟨rexFunctors κ A.obj D, inferInstance⟩ : QCat.{w + 1}) ⟶
      ⟨rexFunctors κ (saturatedQCat e M).obj D, inferInstance⟩ :=
    ObjectProperty.homMk (rexFunctors.restrict D G.hom)
  let q : (⟨rexFunctors κ (saturatedQCat e M).obj D, inferInstance⟩ : QCat.{w + 1}) ⟶
      ⟨rexFunctors κ A.obj D, inferInstance⟩ :=
    ObjectProperty.homMk (rexFunctors.restrict D F.hom)
  have : PreservesColimitsOfSize.{w, w + 1} i.hom := preservesColimitsOfSize_restrict G.hom
  have : PreservesColimitsOfSize.{w, w + 1} q.hom := preservesColimitsOfSize_restrict F.hom
  have hiq : i ≫ q = ObjectProperty.homMk (rexFunctors.restrict D (F ≫ G).hom)  :=
    ObjectProperty.hom_ext _ (restrict_comp F.hom G.hom)
  refine isCardinalAccessible_of_retract hκ hκ' i q (hiq ▸ hFG.rexFunctors_restrict (κ := κ) D)
    (fun x y ⟨ρ⟩ hy a ↦ ?_)
    (fun x hx ↦ (h₂ _).2 fun m ↦ ?_) fun y hy a ↦ ?_
  · have := hy a
    exact IsCardinalCompact.of_retract (y := (evalAt a D).app _ y.val)
      (ρ.map (mapHomotopyCategory ((rexFunctors κ A.obj D).ι ≫ evalAt a D)))
  · exact (evalAt_restrict G.hom x m).symm ▸ hx _
  · exact (evalAt_restrict F.hom y a).symm ▸ (h₂ y).1 hy _

end RexFunctors

end SSet
