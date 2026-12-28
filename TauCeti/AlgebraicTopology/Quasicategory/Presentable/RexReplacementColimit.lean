/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexMarkedMaps
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCoproduct

/-!
# Saturated replacements send strict homotopy colimits to colimits

Let `L` be a functorial saturated replacement for simplicial sets with marked cocones of `κ`-small
shapes. It gives a functor from simplicial sets with marked cocones to the quasicategory
`SSet.RexCardinal κ`. We show that this functor sends strict pushouts along monomorphisms and strict
coproducts to colimits. The objects of the diagram do not have to be saturated, and only one leg of
the span has to be a monomorphism.

## Main definitions

* `CategoryTheory.WithTerminal.cocone`: the cocone given by a functor on a category with an added
  terminal object.

## Main results

* `SSet.isColimitCocone_strictCocone_replacement_span`: pushouts.
* `SSet.isColimitCocone_strictCocone_replacement_sigma`: coproducts.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.2.4.1 and §5.3.6.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SimplicialCategory
  SimplicialNerve Simplicial Opposite EnrichedCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen

universe w u

/-- The cocone given by a functor on a category with an added terminal object. -/
@[expose, simps]
def CategoryTheory.WithTerminal.cocone {W C : Type*} [Category* W] [Category* C]
    (H : WithTerminal W ⥤ C) : Cocone (WithTerminal.incl ⋙ H) where
  pt := H.obj .star
  ι :=
    { app i := H.map (WithTerminal.homFrom i)
      naturality i j f := by
        exact ((H.map_comp _ _).symm.trans (H.congr_map
          (WithTerminal.starTerminal.hom_ext _ _))).trans (Category.comp_id _).symm }

namespace SSet

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {L : ShapeMarked T ⥤ (saturated e).FullSubcategory} (η : 𝟭 _ ⟶ L ⋙ (saturated e).ι)
  (hη : ∀ A, IsColimitCellular e (η.app A))

include hκ hη in
private lemma kanComplex_markedMaps (A : ShapeMarked T) (Y : RexSimplicial.{w, max w u} κ) :
    KanComplex ((markedMaps e hK A).obj Y) :=
  ((L.obj A).property.isColimitPresentation
    ((ShapeMarked.uliftFunctor.{w, u} e).map (η.app A)) (hη A)).kanComplex_relationMaps_obj
      (B := saturatedQCat e (L.obj A)) hK (isRexObject_saturatedQCat hκ hK (L.obj A)) Y

/-- Restriction to the elements of the diagram, through the replacement of the colimit. -/
private lemma eHomWhiskerRight_comp_toMarkedMaps {A B : ShapeMarked T} (f : A ⟶ B)
    (Y : RexSimplicial.{w, max w u} κ) :
    eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map (L.map f)) Y ≫
        (toMarkedMaps e hκ hK (η.app A)).app Y =
      (toMarkedMaps e hκ hK (η.app B)).app Y ≫ (markedMapsRestrict e hK f).app Y :=
  (toMarkedMaps_app_comp e hκ hK f _ _ (L.map f) (η.naturality f) Y).symm

section Span

variable {H : WithTerminal SpanShape.{w} ⥤ ShapeMarked T}
  (hH : IsColimit (WithTerminal.cocone H))
  (hm : Mono (uliftFunctor.{u}.map (H.map (WithTerminal.incl.map (spanInit true))).right))

include hη hH hm in
/-- **Replacements of strict pushouts are pushouts.** Let `H` be a pushout square of simplicial sets
with marked cocones, one leg of which is a monomorphism. Then the replacement of `H` gives a colimit
cocone in `RexCardinal κ`. -/
theorem isColimitCocone_strictCocone_replacement_span
    {ρ : (Λ[2, 0] : SSet.{max w u + 1}) ⟶ nerve (AsSmall.{max w u + 1} SpanShape.{w})}
    (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome true)))))
    (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome false))))) :
    IsColimitCocone (strictCocone ρ (liftDiagram e hκ hK (H ⋙ L))) := by
  let f (j : Bool) := H.map (WithTerminal.incl.map (spanInit.{w} j))
  let k (j : Bool) := H.map (WithTerminal.homFrom (spanSome.{w} j))
  have hfk (j : Bool) : f j ≫ k j = H.map (WithTerminal.homFrom spanNone) :=
    (H.map_comp _ _).symm.trans (H.congr_map (WithTerminal.starTerminal.hom_ext _ _))
  have hk (j : Bool) (Y) := eHomWhiskerRight_comp_toMarkedMaps e hκ hK η (k j) Y
  have hT (j : Bool) (Y) : (toMarkedMaps e hκ hK (η.app (H.obj (.of (spanSome j))))).app Y ≫
      (markedMapsRestrict e hK (f j)).app Y =
        eHomWhiskerRight SSet ((liftDiagram e hκ hK (H ⋙ L)).map (WithTerminal.incl.map
          (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome j))))) Y ≫
            (toMarkedMaps e hκ hK (η.app (H.obj (.of spanNone)))).app Y := by
    refine (eHomWhiskerRight_comp_toMarkedMaps e hκ hK η (f j) Y).symm.trans ?_
    exact congrArg (fun g : spanNone.{w} ⟶ spanSome j ↦ eHomWhiskerRight SSet
      ((saturatedToRex e hκ hK).map (L.map (H.map (WithTerminal.incl.map g)))) Y ≫
        (toMarkedMaps e hκ hK (η.app (H.obj (.of spanNone)))).app Y) (Subsingleton.elim _ _)
  refine isColimitCocone_horn₂₀_of_copresheaves _ isInitialSpan hρ₁ hρ₂
    (kanComplex_markedMaps e hκ hK η hη (H.obj (.of spanNone)))
    (kanComplex_markedMaps e hκ hK η hη (H.obj (.of (spanSome false))))
    (markedMapsRestrict e hK (f true)) (markedMapsRestrict e hK (f false))
    (fibration_markedMapsRestrict_app e hK _ hm)
    (toMarkedMaps e hκ hK (η.app _)) (rlp_toMarkedMaps_app e hκ hK _ (hη _))
    (toMarkedMaps e hκ hK (η.app _)) (rlp_toMarkedMaps_app e hκ hK _ (hη _))
    (toMarkedMaps e hκ hK (η.app _)) (rlp_toMarkedMaps_app e hκ hK _ (hη _))
    (hT true) (hT false)
    (fun Y ↦ ?_) fun Y ↦ ?_
  · refine (congrArg (· ≫ _) (hk true Y)).trans (Eq.trans ?_ (congrArg (· ≫ _) (hk false Y)).symm)
    have h := (markedMapsRestrict_app_comp e hK (f true) (k true) Y).trans
      ((congrArg (fun g ↦ (markedMapsRestrict e hK g).app Y)
        ((hfk true).trans (hfk false).symm)).trans
        (markedMapsRestrict_app_comp e hK (f false) (k false) Y).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)
  · intro X Z i hi
    have : Mono i := hi
    refine ⟨fun {t b} sq ↦ ?_⟩
    let b₁ : Z ⟶ (markedMaps e hK (H.obj (.of (spanSome true)))).obj Y := b ≫ pullback.fst _ _
    let b₂ : Z ⟶ (markedMaps e hK (H.obj (.of (spanSome false)))).obj Y := b ≫ pullback.snd _ _
    let v : ∀ j : SpanShape.{w}, Z ⟶ (markedMaps e hK (H.obj (WithTerminal.incl.obj j))).obj Y :=
      fun j ↦ match j with
      | Option.none => b₁ ≫ (markedMapsRestrict e hK (f true)).app Y
      | Option.some ⟨true⟩ => b₁
      | Option.some ⟨false⟩ => b₂
    have hb : b₁ ≫ (markedMapsRestrict e hK (f true)).app Y =
        b₂ ≫ (markedMapsRestrict e hK (f false)).app Y :=
      (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)
    have h₁ : i ≫ b₁ = t ≫ (toMarkedMaps e hκ hK (η.app (H.obj .star))).app Y ≫
        (markedMapsRestrict e hK (k true)).app Y := by
      refine Eq.trans ?_ (congrArg (t ≫ ·) (hk true Y))
      exact (sq.w_assoc _).symm.trans (congrArg (t ≫ ·) (pullback.lift_fst _ _ _))
    have h₂ : i ≫ b₂ = t ≫ (toMarkedMaps e hκ hK (η.app (H.obj .star))).app Y ≫
        (markedMapsRestrict e hK (k false)).app Y := by
      refine Eq.trans ?_ (congrArg (t ≫ ·) (hk false Y))
      exact (sq.w_assoc _).symm.trans (congrArg (t ≫ ·) (pullback.lift_snd _ _ _))
    obtain ⟨l, hl, hl'⟩ := exists_comp_toMarkedMaps_eq e hκ hK _ hH (S := L.obj (H.obj .star))
      (η.app (H.obj .star)) (hη _) Y i v (by
        rintro _ _ (_ | ⟨⟨_ | _⟩⟩)
        · exact (congrArg (_ ≫ ·) ((congrArg (fun g ↦ (markedMapsRestrict e hK g).app Y)
            ((WithTerminal.incl ⋙ H).map_id _)).trans (markedMapsRestrict_id_app e hK _ Y))).trans
              (Category.comp_id _)
        · exact hb.symm
        · rfl) t (by
        rintro (_ | ⟨_ | _⟩)
        · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
          refine (Category.assoc _ _ _).trans (congrArg (t ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) ((markedMapsRestrict_app_comp e hK (f true) (k true) Y).trans ?_))))
          exact congrArg (fun g ↦ (markedMapsRestrict e hK g).app Y) (hfk true)
        · exact h₂
        · exact h₁)
    refine ⟨⟨l, hl, pullback.hom_ext ?_ ?_⟩⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) ((pullback.lift_fst _ _ _).trans
        (hk true Y))).trans ?_)
      exact hl' (spanSome true)
    · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) ((pullback.lift_snd _ _ _).trans
        (hk false Y))).trans ?_)
      exact hl' (spanSome false)

end Span

section Coproduct

variable {I₀ : Type w} {H : WithTerminal (Discrete I₀) ⥤ ShapeMarked T}
  (hH : IsColimit (WithTerminal.cocone H))

include hη hH in
/-- **Replacements of strict coproducts are coproducts.** Let `H` be a coproduct cocone of
simplicial sets with marked cocones. Then the replacement of `H` gives a colimit cocone in
`RexCardinal κ`. -/
theorem isColimitCocone_strictCocone_replacement_sigma {I : Type (max w u + 1)} (b : I ≃ I₀)
    {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶
      nerve (AsSmall.{max w u + 1} (Discrete I₀))}
    (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩))) :
    IsColimitCocone (strictCocone ρ (liftDiagram e hκ hK (H ⋙ L))) := by
  have : Small.{w} I := ⟨_, ⟨b⟩⟩
  have : Small.{max w u} I := small_lift.{_, max w u, w} I
  have := hasLimitsOfShape_widePullbackShape.{max w u} I
  let k (j : I₀) := H.map (WithTerminal.homFrom (Discrete.mk j))
  have hk (j : I₀) (Y) := eHomWhiskerRight_comp_toMarkedMaps e hκ hK η (k j) Y
  refine isColimitCocone_sigma_of_copresheaves _ (b := fun i ↦ AsSmall.up.obj ⟨b i⟩) hρ
    (P := fun i ↦ markedMaps e hK (H.obj (.of ⟨b i⟩)))
    (fun i ↦ kanComplex_markedMaps e hκ hK η hη _) (fun i ↦ toMarkedMaps e hκ hK (η.app _))
    (fun i ↦ rlp_toMarkedMaps_app e hκ hK _ (hη _)) fun Y X Z i hi ↦ ?_
  have : Mono i := hi
  refine ⟨fun {t s} sq ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : ∀ j : Discrete I₀,
      Z ⟶ (markedMaps e hK (H.obj (WithTerminal.incl.obj j))).obj Y,
      ∀ i, v ⟨b i⟩ = s ≫ WidePullback.π _ i :=
    exists_forall_apply_eq b
      (P := fun j ↦ Z ⟶ (markedMaps e hK (H.obj (WithTerminal.incl.obj ⟨j⟩))).obj Y)
      fun i ↦ s ≫ WidePullback.π _ i
  obtain ⟨l, hl, hl'⟩ := exists_comp_toMarkedMaps_eq e hκ hK _ hH (S := L.obj (H.obj .star))
    (η.app (H.obj .star)) (hη _) Y i v (by
      rintro j j' g
      obtain rfl : j = j' := Discrete.ext (Discrete.eq_of_hom g)
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact (congrArg (_ ≫ ·) ((congrArg (fun g ↦ (markedMapsRestrict e hK g).app Y)
        ((WithTerminal.incl ⋙ H).map_id _)).trans (markedMapsRestrict_id_app e hK _ Y))).trans
          (Category.comp_id _)) t (by
      rintro ⟨j⟩
      obtain ⟨i', rfl⟩ := b.surjective j
      refine (congrArg (i ≫ ·) (hv i')).trans ?_
      refine Eq.trans ?_ (congrArg (t ≫ ·) (hk (b i') Y))
      exact (sq.w_assoc _).symm.trans (congrArg (t ≫ ·) (WidePullback.lift_π _ _ _ _ _)))
  refine ⟨⟨l, hl, WidePullback.hom_ext _ _ _ (fun i' ↦ ?_) (toUnit_unique _ _)⟩⟩
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (l ≫ ·) (WidePullback.lift_π _ _ _ _ i')).trans ?_
  refine (congrArg (l ≫ ·) (hk (b i') Y)).trans ?_
  exact (hl' ⟨b i'⟩).trans (hv i')

end Coproduct

end SSet
