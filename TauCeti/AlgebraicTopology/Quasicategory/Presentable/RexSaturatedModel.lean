/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPushout
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.SimplicialNerve.Equivalence

/-!
# Saturated models of the objects of `RexCardinal κ`

Every small quasicategory with `κ`-small colimits becomes a saturated simplicial set with marked
cocones by marking all its colimit cocones. So every object of `RexCardinal κ` is given by a
saturated object, and every edge by a morphism of saturated objects. We show that the morphisms of
saturated objects which are cellular or categorical equivalences are equivalences in
`RexCardinal κ`.

## Main definitions

* `SSet.markedModel`: a small simplicial set with all its colimit cocones marked.
* `SSet.saturatedHom`: the morphism in the homotopy category of `RexCardinal κ` given by a morphism
  of saturated objects.

## Main results

* `SSet.isIso_saturatedHom_of_cellular`, `SSet.isIso_saturatedHom_of_isCategoricalEquivalence`.
* `SSet.exists_iso_saturatedVertex`, `SSet.exists_saturatedHom_comp_eq`: every object is given by a
  saturated object, and every morphism by a morphism of saturated objects.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.6.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite MorphismProperty

universe w u

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))

/-- A small simplicial set with all its colimit cocones marked. -/
@[expose]
def markedModel (L : SSet.{w}) : ShapeMarked T :=
  .mk L (fun i ↦ {φ : T i ⟶ L // IsColimitCocone ((e i).hom ≫ uliftFunctor.{u}.map φ)})
    fun _ φ ↦ φ.val

/-- A map that preserves colimits sends marked cocones to marked cocones. -/
@[expose]
def markedModelMap {L L' : SSet.{w}} (f : L ⟶ L')
    (hf : PreservesColimitsOfShapes K (uliftFunctor.{u}.map f)) :
    markedModel e L ⟶ markedModel e L' :=
  ShapeMarked.homMk f (fun i φ ↦ ⟨φ.val ≫ f, by
    rw [Functor.map_comp, ← Category.assoc]
    exact hf i _ φ.property⟩) fun _ _ ↦ rfl

variable (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

include hK in
/-- The marked model of an object of `RexCardinal κ` is saturated. -/
lemma saturated_markedModel {L : SSet.{w}} [Quasicategory (uliftFunctor.{u}.obj L)]
    (hL : IsRexObject κ (⟨uliftFunctor.{u}.obj L, inferInstance⟩ : QCat.{max w u})) :
    saturated e (markedModel e L) where
  quasicategory := ‹_›
  isColimitCocone m := (ULift.down m).property
  exists_marked {i} f := by
    obtain ⟨φ, hφ, hφ'⟩ := (hK.hasColimitsOfShapes_iff _).2 hL.hasCardinalSmallColimits i f
    obtain ⟨ψ, hψ⟩ := uliftFunctor.{u, w}.map_surjective ((e i).inv ≫ φ)
    have h : (e i).hom ≫ uliftFunctor.{u}.map ψ = φ := by rw [hψ, Iso.hom_inv_id_assoc]
    exact ⟨⟨⟨ψ, h ▸ hφ'⟩⟩, (congrArg (join.inl _ _ ≫ ·) h).trans hφ⟩

/-- The morphism in the homotopy category of `RexCardinal κ` given by a morphism of saturated
objects. -/
@[expose]
noncomputable def saturatedHom {M N : (saturated e).FullSubcategory} (f : M ⟶ N) :
    mk (saturatedVertex e hκ hK M) ⟶ mk (saturatedVertex e hκ hK N) :=
  homMk (edgeMk ((saturatedToRex e hκ hK).map f))

lemma saturatedHom_def {M N : (saturated e).FullSubcategory} (f : M ⟶ N) :
    saturatedHom e hκ hK f = homMk (edgeMk ((saturatedToRex e hκ hK).map f)) := by
  rfl

@[reassoc (attr := simp)]
lemma saturatedHom_comp {M N P : (saturated e).FullSubcategory} (f : M ⟶ N) (g : N ⟶ P) :
    saturatedHom e hκ hK f ≫ saturatedHom e hκ hK g = saturatedHom e hκ hK (f ≫ g) := by
  exact (homMk_edgeMk_comp _ _).trans (congrArg (fun h ↦ homMk (edgeMk h))
    ((saturatedToRex e hκ hK).map_comp f g).symm)

/-- Cellular morphisms between saturated objects are equivalences. -/
theorem isIso_saturatedHom_of_cellular {M N : (saturated e).FullSubcategory} (f : M ⟶ N)
    (hf : IsColimitCellular e f.hom) : IsIso (saturatedHom e hκ hK f) := by
  refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
    (isEquivalence_edgeMk_of_rlp fun Y X Z i hi ↦ ⟨fun {t v} sq ↦ ?_⟩)
  have : Mono i := hi
  let V : Discrete PUnit.{w + 1} ⥤ (saturated e).FullSubcategory := (Functor.const _).obj M
  let c₀ : Cocone (V ⋙ (saturated e).ι) := { pt := M.obj, ι := Discrete.natTrans fun _ ↦ 𝟙 _ }
  let hc₀ : IsColimit c₀ :=
    { desc s := s.ι.app ⟨⟨⟩⟩
      fac s j := Category.id_comp _
      uniq s m hm := (Category.id_comp _).symm.trans (hm ⟨⟨⟩⟩) }
  obtain ⟨l, hl, hl'⟩ := exists_comp_eHomWhiskerRight_saturatedToRex_eq e hκ hK V hc₀ f.hom hf
    (fun _ ↦ f) (fun _ ↦ (Category.id_comp _).symm) Y i (fun _ ↦ v) (fun _ _ _ ↦ by
      refine (congrArg (_ ≫ ·) ((congrArg (fun g ↦ eHomWhiskerRight SSet g Y)
        ((saturatedToRex e hκ hK).map_id M)).trans (eHomWhiskerRight_id _ _ _))).trans
          (Category.comp_id _)) t fun _ ↦ sq.w.symm
  exact ⟨⟨l, hl, hl' ⟨⟨⟩⟩⟩⟩

/-- Categorical equivalences between saturated objects are equivalences. -/
theorem isIso_saturatedHom_of_isCategoricalEquivalence {M N : (saturated e).FullSubcategory}
    (f : M ⟶ N) (hf : QCat.IsCategoricalEquivalence (saturatedQCatMap e f)) :
    IsIso (saturatedHom e hκ hK f) := by
  have h := isEquivalence_edgeEquiv_rexCardinal hf (isRexObject_saturatedQCat hκ hK M)
    (isRexObject_saturatedQCat hκ hK N)
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
    ((congrArg Edge.IsEquivalence (edgeEquiv_symm_eq_edgeMk_rexHom
      (isRexObject_saturatedQCat hκ hK M) (isRexObject_saturatedQCat hκ hK N)
      (saturatedQCatMap e f) (preservesCardinalSmallColimits_saturatedQCatMap hK f))).mp h)

/-- Every object of `RexCardinal κ` is given by a saturated object. -/
theorem exists_iso_saturatedVertex (x : RexCardinal.{w, max w u} κ _⦋0⦌) :
    ∃ M : (saturated e).FullSubcategory, Nonempty (mk (saturatedVertex e hκ hK M) ≅ mk x) := by
  obtain ⟨L, _, hL, a, ha⟩ := exists_isEquivalence_rexCardinal.{w, u} x
  exact ⟨⟨markedModel e L, saturated_markedModel e hK hL⟩, nonempty_iso_mk_iff.2 ⟨a, ha⟩⟩

/-- Every morphism of the homotopy category of `RexCardinal κ` out of a marked model is given by a
morphism of saturated objects. -/
theorem exists_saturatedHom_comp_eq {L : SSet.{w}} [Quasicategory (uliftFunctor.{u}.obj L)]
    (hL : IsRexObject κ (⟨uliftFunctor.{u}.obj L, inferInstance⟩ : QCat.{max w u}))
    {x y : RexCardinal.{w, max w u} κ _⦋0⦌}
    (a : mk (saturatedVertex e hκ hK ⟨markedModel e L, saturated_markedModel e hK hL⟩) ⟶ mk x)
    (f : mk x ⟶ mk y) :
    ∃ (N : (saturated e).FullSubcategory)
      (g : ⟨markedModel e L, saturated_markedModel e hK hL⟩ ⟶ N)
      (b : mk (saturatedVertex e hκ hK N) ⟶ mk y), IsIso b ∧
        saturatedHom e hκ hK g ≫ b = a ≫ f := by
  obtain ⟨a, rfl⟩ := homMk_surjective a
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨E, _, hE, i, _, hi, b, hb, h⟩ := exists_mono_model.{w, u} hL a f
  exact ⟨⟨markedModel e E, saturated_markedModel e hK hE⟩, ObjectProperty.homMk
    (markedModelMap e i ((hK.preservesColimitsOfShapes_iff _).2 hi)), homMk b,
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hb, h⟩

end SSet
