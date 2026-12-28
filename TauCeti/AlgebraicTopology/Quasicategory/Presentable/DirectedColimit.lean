/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexMonadic
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictColimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WithTerminal
public import TauCeti.CategoryTheory.WithTerminal.Cocone
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FreeCompletion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialNerve.NatTrans

/-!
# Strict directed colimits of quasicategories are colimits in Cat∞

Let `κ` be an uncountable regular cardinal. A strict `κ`-directed colimit of small quasicategories
is a colimit in Cat∞.

Let `X` be the strict colimit of the quasicategories `X d`, and `X'` a colimit in Cat∞, with the
comparison `e : X' ⟶ X`. Let `F` be the free completion under `κ`-small colimits. It has a
functorial strict model which preserves `κ`-directed colimits, and strict `κ`-directed colimits are
colimits in `RexCardinal κ`. So `F X` is the colimit of the `F (X d)`, and `F` sends `e` to an
equivalence. Since quasicategories embed in their free completions, `e` is fully faithful. It is
essentially surjective since every vertex of `X` comes from some `X d`.

## Main definitions

* `SSet.catInftyDiagram`: the diagram in Cat∞ given by a strict diagram of small quasicategories.

## Main results

* `SSet.isColimitCocone_catInftyDiagram`.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4 and Proposition 5.3.6.2.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite SSet.QCat

universe w

namespace SSet

open HomotopyCategory

section FullyFaithful

/-- The functors that induce weak homotopy equivalences of mapping spaces. -/
private abbrev FF : MorphismProperty QCat.{w} :=
  fun _ _ f ↦ ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b f.hom)

private lemma FF.comp {A B C : QCat.{w}} {f : A ⟶ B} {g : B ⟶ C} (hf : FF f) (hg : FF g) :
    FF (f ≫ g) := fun a b ↦ by
  have := hf a b
  have := hg (f.hom.app _ a) (f.hom.app _ b)
  change IsWeakHomotopyEquivalence (rightMappingSpace.map a b (f.hom ≫ g.hom))
  rw [rightMappingSpace.map_comp]
  infer_instance

private lemma FF.of_comp {A B C : QCat.{w}} {f : A ⟶ B} {g : B ⟶ C} (h : FF (f ≫ g)) (hg : FF g) :
    FF f := fun a b ↦ by
  have := hg (f.hom.app _ a) (f.hom.app _ b)
  have h : IsWeakHomotopyEquivalence (rightMappingSpace.map a b (f.hom ≫ g.hom)) := h a b
  rw [rightMappingSpace.map_comp] at h
  exact .of_postcomp _ (rightMappingSpace.map (f.hom.app _ a) (f.hom.app _ b) g.hom)

private lemma FF.congr {A B : QCat.{w}} {f g : A ⟶ B} (h : EquivalentFunctors f.hom g.hom)
    (hf : FF f) : FF g :=
  fun a b ↦ (h.isWeakHomotopyEquivalence_map_iff a b).1 (hf a b)

private lemma FF.of_isEquivalence {x y : catInfty.{w} _⦋0⦌} {e : Edge x y} (he : e.IsEquivalence) :
    FF (catInfty.functor e) :=
  ((isCategoricalEquivalence_iff _).1 (catInfty.isCategoricalEquivalence_functor he)).1

variable {κ : Cardinal.{w}}
  {L : (⟨catInfty.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶ ⟨RexCardinal.{w, w} κ, inferInstance⟩}
  (adj : Bicategory.Adjunction L (rexForgetFunctor κ))

include adj in
/-- **The unit of the free completion is fully faithful.** -/
private lemma exists_unit_FF (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (x : catInfty.{w} _⦋0⦌) :
    ∃ u : Edge x ((rexForget κ).app _ (L.hom.app _ x)),
      adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) = HomotopyCategory.homMk u ∧
        FF (catInfty.functor u) := by
  obtain ⟨_, hη⟩ := adj.exists_homotopy_unit
  obtain ⟨u, -, hu⟩ := hη x
  refine ⟨u, hu, ?_⟩
  obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
  have := hK.small
  obtain ⟨B, k, hk⟩ := exists_isFreeCompletion K X.obj.toSSet
  have := hk.quasicategory
  have := (hK.hasColimitsOfShapes_iff _).1 hk.hasColimitsOfShapes
  let B' : QCat.{w} := ⟨B, inferInstance⟩
  have : Quasicategory X.obj.toSSet := X.property
  let k' : CatInftyΔ.toQCat.obj X ⟶ B' := ObjectProperty.homMk k
  have hB := isRexObject_of_hasCardinalSmallColimits hκ' B'
  have hk' : FF k' := fun a b ↦
    isWeakHomotopyEquivalence_map_of_isColimitPresentation hκ hκ' hK hk a b
  let k₀ : X ⟶ CatInftyΔ.ofQCat B' := ObjectProperty.homMk (InducedCategory.homMk k)
  let m : Edge ((vertexEquiv _).symm X)
      ((rexForget κ).app _ ((vertexEquiv _).symm (rexMk B' hB))) :=
    (edgeMk k₀).ofEq rfl (rexForget_app_vertexEquiv_symm hB).symm
  have hmk : m.edge = (edgeMk k₀).edge :=
    Edge.ofEq_edge _ rfl (rexForget_app_vertexEquiv_symm hB).symm
  have hm : IsUniversalArrow (rexForget κ) m :=
    isUniversalArrow_of_isFreeCompletion hK hB (k := k') hk m rfl rfl hmk
  have hm' : FF (catInfty.functor m) :=
    (congrArg (fun a : Arrow QCat.{w} ↦ FF a.hom)
      (catInfty.arrow_functor_eq m k₀ hmk)).mpr hk'
  obtain ⟨θ, hi, h⟩ := adj.exists_isEquivalence_of_isUniversalArrow hm hu
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 h
  exact (hm'.congr (catInfty.equivalentFunctors_comp σ).symm).of_comp
    (f := catInfty.functor u) (.of_isEquivalence (hi.map _))

include adj in
/-- An edge of Cat∞ that the free completion sends to an equivalence is fully faithful. -/
private lemma FF.of_map (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) {x y : catInfty.{w} _⦋0⦌}
    (e : Edge x y) (he : (e.map L.hom).IsEquivalence) : FF (catInfty.functor e) := by
  obtain ⟨u, hu, hu'⟩ := exists_unit_FF adj hκ hκ' x
  obtain ⟨v, hv, hv'⟩ := exists_unit_FF adj hκ hκ' y
  let f := (e.map L.hom).map (rexForget κ)
  have h : homMk e ≫ homMk v = homMk u ≫ homMk f := by
    rw [← hu, ← hv]
    exact adj.mapHomotopyCategory.unit.naturality (homMk e)
  obtain ⟨g, hg⟩ := homMk_surjective (homMk e ≫ homMk v)
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff e v g).1 hg.symm
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff u f g).1 (h.symm.trans hg.symm)
  have hf : FF (catInfty.functor f) := .of_isEquivalence (he.map _)
  exact (FF.congr ((catInfty.equivalentFunctors_comp τ).trans
    (catInfty.equivalentFunctors_comp σ).symm) (hu'.comp hf)).of_comp hv'

private lemma exists_app_eq_of_arrow_eq {A A' B : QCat.{w}} (a : A ⟶ B) (a' : A' ⟶ B)
    (h : Arrow.mk a = Arrow.mk a') (x : A'.obj _⦋0⦌) : ∃ z, a.hom.app _ z = a'.hom.app _ x := by
  obtain rfl : A = A' := congrArg (·.left) h
  obtain rfl := Arrow.mk_injective _ _ h
  exact ⟨x, rfl⟩

private lemma exists_app_eq {I : Type*} [Nonempty I] {A A' : I → QCat.{w}} {B B' : QCat.{w}}
    (a : ∀ i, A i ⟶ B) (a' : ∀ i, A' i ⟶ B') (h : ∀ i, Arrow.mk (a i) = Arrow.mk (a' i))
    (hs : ∀ y : B'.obj _⦋0⦌, ∃ i x, (a' i).hom.app _ x = y) (y : B.obj _⦋0⦌) :
    ∃ i x, (a i).hom.app _ x = y := by
  obtain rfl : B = B' := congrArg (·.right) (h (Classical.arbitrary I))
  obtain ⟨i, x, rfl⟩ := hs y
  exact ⟨i, exists_app_eq_of_arrow_eq _ _ (h i) x⟩

private lemma exists_isEquivalence_app {X Y : SSet.{w}} [Quasicategory Y] {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) (x : X _⦋0⦌) :
    ∃ e : Edge (f.app _ x) (g.app _ x), e.IsEquivalence := by
  obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 h
  refine ⟨(ihomEdgeEquiv _ _ a).component x, ?_⟩
  rw [Homotopy.component_eq_ofEq_map_evalAt, Equiv.symm_apply_apply]
  exact (Edge.isEquivalence_ofEq_iff _ _).2 (ha.map _)

end FullyFaithful

section Diagram

/-- The diagram of quasicategories in Cat∞ given by a strict diagram of small quasicategories. The
quasicategories are replaced by their universe lifts. -/
@[expose]
noncomputable def catInftyDiagram {J : Type w} [SmallCategory J] (H : J ⥤ SSet.{w})
    (hH : ∀ j, Quasicategory (H.obj j)) : J ⥤ CatInftyΔ.{w} where
  obj j := CatInftyΔ.ofQCat ⟨SSet.uliftFunctor.{w, w}.obj (H.obj j), inferInstance⟩
  map f := ObjectProperty.homMk (InducedCategory.homMk (SSet.uliftFunctor.{w, w}.map (H.map f)))
  map_id j := by
    refine congrArg (fun g ↦ ObjectProperty.homMk (InducedCategory.homMk g)) ?_
    rw [H.map_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    refine congrArg (fun g ↦ ObjectProperty.homMk (InducedCategory.homMk g)) ?_
    rw [H.map_comp, Functor.map_comp]
    rfl

/-- The simplicial sets without marked cocones. -/
private def unmarkedFunctor {ι : Type w} (T : ι → SSet.{w}) : SSet.{w} ⥤ ShapeMarked T where
  obj X := .unmarked T X
  map f := ShapeMarked.unmarkedDesc f
  map_id _ := ShapeMarked.unmarked_hom_ext rfl
  map_comp _ _ := ShapeMarked.unmarked_hom_ext rfl

private def unmarkedAdjunction {ι : Type w} (T : ι → SSet.{w}) :
    unmarkedFunctor T ⊣ Comma.snd _ _ :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := f.right
          invFun f := ShapeMarked.unmarkedDesc f
          left_inv _ := ShapeMarked.unmarked_hom_ext rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := ShapeMarked.unmarked_hom_ext rfl
      homEquiv_naturality_right _ _ := rfl }

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {D : Type w} [Preorder D]
  [CategoryTheory.IsCardinalFiltered D κ]

omit [Fact κ.IsRegular] [CategoryTheory.IsCardinalFiltered D κ] in
/-- The forgetful functor sends a strict diagram of quasicategories with `κ`-small colimits to the
strict diagram of the underlying quasicategories. -/
lemma liftDiagram_comp_rexForget {ι : Type w} {K : ι → SSet.{w}} {T : ι → SSet.{w}}
    (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i)) (hκ : Cardinal.aleph0 < κ)
    (hK : IsCardinalShapeFamily κ K) (G : WithTerminal D ⥤ (saturated e).FullSubcategory)
    (hG : ∀ j, Quasicategory ((G ⋙ (saturated e).ι ⋙ Comma.snd _ _).obj j)) :
    nerveToSimplicialNerve (liftDiagram e hκ hK G) ≫ rexForget κ =
      nerveToSimplicialNerve (WithTerminal.map AsSmall.down ⋙
        catInftyDiagram (G ⋙ (saturated e).ι ⋙ Comma.snd _ _) hG) := by
  refine (nerveToSimplicialNerve_comp_simplicialNerveMap _ _).trans (congrArg _ ?_)
  exact CategoryTheory.Functor.hext (fun j ↦ rfl) fun i j f ↦ heq_of_eq ((Equiv.symm_apply_eq _).2
    (WideSubcategory.eHomEquiv_ι ((liftDiagram e hκ hK G).map f).hom))

omit [Fact κ.IsRegular] in
/-- The replacement of a simplicial set without marked cocones is a free completion. -/
private lemma isFreeCompletion_replacement {ι : Type w} {K : ι → SSet.{w}} {T : ι → SSet.{w}}
    (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i)) {X : SSet.{w}} {B : ShapeMarked T}
    (q : ShapeMarked.unmarked T X ⟶ B) (hB : saturated e B) (hq : IsColimitCellular e q) :
    IsFreeCompletion K (SSet.uliftFunctor.{w, w}.map q.right) := by
  let U := ShapeMarked.uliftFunctor.{w, w} e
  have h := IsSaturated.isColimitPresentation (B := U.obj B) hB (U.map q) hq
  have hE (i : ι) : IsEmpty ((U.obj (.unmarked T X)).Label i) :=
    ⟨fun m ↦ isEmptyElim (ShapeMarked.uliftLabelEquiv e _ i m)⟩
  have hR : (fun i φ ↦ ∃ m : (U.obj (.unmarked T X)).Label i,
      (U.obj (.unmarked T X)).marked m = φ) = fun _ _ ↦ False := by
    funext i φ
    exact eq_false fun ⟨m, _⟩ ↦ (hE i).false m
  exact (congrArg (fun R ↦ IsColimitPresentation K R _) hR).mp h

/-- **Strict `κ`-directed colimits of small quasicategories are colimits in Cat∞.** -/
theorem isColimitCocone_catInftyDiagram (hκ : Cardinal.aleph0 < κ) (H : WithTerminal D ⥤ SSet.{w})
    (hH : ∀ j, Quasicategory (H.obj j)) (hc : IsColimit (WithTerminal.toCocone H)) :
    IsColimitCocone (nerve.joinWithTerminal (AsSmall.{w + 1} D) ≫
      nerveToSimplicialNerve (WithTerminal.map AsSmall.down ⋙ catInftyDiagram H hH)) := by
  have hκr : κ.IsRegular := Fact.out
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w} κ
  obtain ⟨T, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, w} hκ hK
  have := hR' D
  let G : WithTerminal D ⥤ (saturated e).FullSubcategory :=
    (saturated e).lift (H ⋙ unmarkedFunctor T ⋙ R) fun _ ↦ (hR _).saturated
  have := (unmarkedAdjunction T).leftAdjoint_preservesColimits
  have hg := isColimitCocone_liftDiagram e hκ hK η hR hη hR' G
    (isColimitOfPreserves (unmarkedFunctor T ⋙ R ⋙ Comma.snd _ _) hc :)
  let H' := G ⋙ (saturated e).ι ⋙ Comma.snd _ _
  have hH' (j) : Quasicategory (H'.obj j) :=
    (quasicategory_uliftFunctor_obj_iff.{w, w} _).1 (hR _).saturated.quasicategory
  let J := WithTerminal.map (AsSmall.down.{w, w, w + 1} (C := D))
  let θ : catInftyDiagram H hH ⟶ catInftyDiagram H' hH' :=
    { app j := ObjectProperty.homMk (InducedCategory.homMk (SSet.uliftFunctor.{w, w}.map
        (η.app (.unmarked T (H.obj j))).right))
      naturality i j f := by
        refine congrArg (fun g ↦ ObjectProperty.homMk (InducedCategory.homMk g))
          (?_ : SSet.uliftFunctor.map (H.map f) ≫ SSet.uliftFunctor.map _ =
            SSet.uliftFunctor.map _ ≫ SSet.uliftFunctor.map (H'.map f))
        refine (SSet.uliftFunctor.{w, w}.map_comp _ _).symm.trans
          (.trans ?_ (SSet.uliftFunctor.{w, w}.map_comp _ _))
        exact congrArg (fun g ↦ SSet.uliftFunctor.{w, w}.map (CommaMorphism.right g))
          (η.naturality ((unmarkedFunctor T).map (H.map f))) }
  obtain ⟨Θ, hΘ⟩ := exists_homotopy_nerveToSimplicialNerve (Functor.whiskerLeft J θ)
  let c := nerve.joinWithTerminal (AsSmall.{w + 1} D) ≫
      nerveToSimplicialNerve (J ⋙ catInftyDiagram H hH)
  let g := nerve.joinWithTerminal (AsSmall.{w + 1} D) ≫
      nerveToSimplicialNerve (liftDiagram e hκ hK G)
  have hg' : nerve.joinWithTerminal (AsSmall.{w + 1} D) ≫
      nerveToSimplicialNerve (J ⋙ catInftyDiagram H' hH') = g ≫ rexForget κ := by
    rw [Category.assoc, liftDiagram_comp_rexForget e hκ hK G hH']
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Homotopy c (g ≫ rexForget κ), ∀ x, (Ψ.component x).edge =
      ((Θ.precomp (nerve.joinWithTerminal _)).component x).edge :=
    hg' ▸ ⟨_, fun _ ↦ rfl⟩
  obtain ⟨L, ⟨adj⟩, -⟩ := exists_adjunction_rexForget.{w} hκ
  have hcL : IsColimitCocone (c ≫ L.hom) := by
    refine adj.isColimitCocone_comp_of_isUniversalArrow Ψ (fun x ↦ ?_) hg
    obtain ⟨l, hl⟩ := nerveEquiv.symm.surjective ((nerve.joinWithTerminal _).app _ x)
    let N := G.obj (J.obj l)
    refine isUniversalArrow_of_isFreeCompletion hK (isRexObject_saturatedQCat hκ hK N)
      (X := ⟨SSet.uliftFunctor.{w, w}.obj (H.obj (J.obj l)), inferInstance⟩)
      (k := ObjectProperty.homMk (SSet.uliftFunctor.{w, w}.map
        (η.app (.unmarked T (H.obj (J.obj l)))).right))
      (isFreeCompletion_replacement e _ N.property (hη _)) _ ?_ ?_ ?_
    · refine (congrArg ((nerveToSimplicialNerve (J ⋙ catInftyDiagram H hH)).app _) hl.symm).trans ?_
      exact nerveToSimplicialNerve_app_vertex _ _
    · refine (congrArg ((nerveToSimplicialNerve (liftDiagram e hκ hK G)).app _) hl.symm).trans ?_
      exact nerveToSimplicialNerve_app_vertex _ _
    · refine (hΨ x).trans (.trans ?_ (hΘ l))
      exact (congrArg Edge.edge (Homotopy.component_precomp _ _ _)).trans
        (congrArg (fun y ↦ (Θ.component y).edge) hl.symm)
  have := hasColimitsOfSize_catInfty.{w}
  have := small_nerve_asSmall.{w, w} D
  obtain ⟨x', E, hE, hleg, hcolim⟩ := adj.exists_edge_of_isColimitCocone_comp hcL
    (HasColimitsOfSize.exists_isColimit_of_small.{w, w + 1} _)
  refine hcolim ((catInfty.isEquivalence_iff E).2 ((isCategoricalEquivalence_iff _).2
    ⟨FF.of_map adj hκr hκ E hE, fun y ↦ ?_⟩))
  -- Every vertex of the colimit comes from a term of the diagram.
  let a : (coslice (join.inl _ _ ≫ c)) _⦋0⦌ := coslice.objEquiv.symm ⟨c, rfl⟩
  have hleg' (k : AsSmall.{w + 1} D) : (coslice.leg a (nerveEquiv.symm k)).edge =
      (edgeMk ((J ⋙ catInftyDiagram H hH).map (WithTerminal.homFrom k))).edge :=
    (coslice.leg_edge_of_comp _ _ a (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) _).trans
      ((congrArg _ (leg_joinWithTerminal_edge k _
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))).trans
          (nerveToSimplicialNerve_app_mk₁ _ _))
  have := isFiltered_of_isCardinalFiltered D κ
  have : Nonempty D := IsFiltered.nonempty
  have : Nonempty (AsSmall.{w + 1} D) := ⟨AsSmall.up.obj (Classical.arbitrary D)⟩
  obtain ⟨k, x, rfl⟩ := exists_app_eq (fun k ↦ catInfty.functor (coslice.leg a (nerveEquiv.symm k)))
    (fun k ↦ CatInftyΔ.toQCat.map ((J ⋙ catInftyDiagram H hH).map (WithTerminal.homFrom k)))
    (fun k ↦ catInfty.arrow_functor_eq _ _ (hleg' k)) (fun z ↦ by
      obtain ⟨d, z', hz⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (SSet.evaluation.obj (op ⦋0⦌)) hc) z.down
      exact ⟨AsSmall.up.obj d, ULift.up z', ULift.ext hz⟩) y
  obtain ⟨l, hl⟩ := hleg (nerveEquiv.symm k)
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hl
  exact ⟨_, exists_isEquivalence_app (catInfty.equivalentFunctors_comp σ) x⟩

end Diagram

end SSet
