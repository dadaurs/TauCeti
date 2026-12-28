/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.CategoryTheory.Category.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.StrictColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexReplacementColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSpanDecomposition
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HeteroMap
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SpanShape

/-!
# The functor from simplicial sets with marked cocones to `Rex_κ`

A functorial saturated replacement `L` gives a functor from the nerve of the category of simplicial
sets with marked cocones of `κ`-small shapes to the quasicategory `SSet.RexCardinal κ`. We show that
it sends pushouts along monomorphisms, and coproducts, to colimits. The cocones in the nerve are
those of `CategoryTheory.nerve.cocone`, which left Kan extensions preserve under the hypotheses of
`SSet.isColimitCocone_cocone_comp_of_isPushout`.

## Main definitions

* `SSet.replacementToRex`: the functor given by a saturated replacement.
* `CategoryTheory.nerve.smallCocone`: the cocone in the nerve given by a functor on a small category
  with an added terminal object.

## Main results

* `SSet.isColimitCocone_smallCocone_comp_replacementToRex_span`: pushouts.
* `SSet.isColimitCocone_smallCocone_comp_replacementToRex_sigma`: coproducts.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w

attribute [local instance] uliftCategory

namespace CategoryTheory.nerve

open SSet SimplicialNerve

variable {C : Type (w + 1)} [Category.{w} C] {W : Type w} [SmallCategory W]

/-- The cocone in the nerve of `C` given by a functor on a small category with an added terminal
object. -/
noncomputable def smallCocone (H : WithTerminal W ⥤ C) :
    join (nerve (ULift.{w + 1} W)) Δ[0] ⟶ nerve C :=
  cocone.{w, w + 1} (WithTerminal.map ULift.downFunctor.{w, w, w + 1} ⋙ H)

lemma smallCocone_eq (H : WithTerminal W ⥤ C) :
    smallCocone H = cocone.{w, w + 1}
      (WithTerminal.map ULift.downFunctor.{w, w, w + 1} ⋙ H) := (rfl)

lemma cocone_comp_nerveMap {W' D : Type (w + 1)} [Category.{w} W'] [Category.{w} D]
    (H : WithTerminal W' ⥤ C) (F : C ⥤ D) :
    cocone.{w, w + 1} H ≫ nerveMap F = cocone.{w, w + 1} (H ⋙ F) := by
  rw [cocone_eq, cocone_eq, Category.assoc]
  rfl

/-- The passage from the simplicial category of small categories to small models. -/
private lemma joinWithTerminal_comp_nerveMapHetero {A : Type (w + 1)} [Category.{w + 1} A]
    {B : Type (w + 1)} [Category.{w} B] (U : A ⥤ B) :
    joinWithTerminal A ≫ nerveMapHetero.{w + 1, w, w + 1} (WithTerminal.map U) =
      join.map (nerveMapHetero.{w + 1, w, w + 1} U) (𝟙 _) ≫ joinWithTerminal.{w, w + 1} B := by
  have h : WithTerminal.incl ⋙ WithTerminal.map U = U ⋙ WithTerminal.incl :=
    Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  refine join_hom_ext_of_isTerminal WithTerminal.starTerminal ?_ ?_ ?_
  · rw [inr_joinWithTerminal_assoc]
    refine (const_comp _ _).trans ?_
    exact congrArg const (nerveMapHetero_app_nerveEquiv_symm.{w + 1, w, w + 1} _ _)
  · rw [join.inr_map_assoc, Category.id_comp, inr_joinWithTerminal]
  · rw [join.inl_map_assoc, inl_joinWithTerminal, inl_joinWithTerminal_assoc]
    exact (nerveMap_comp_nerveMapHetero.{w + 1, w, w + 1} _ _).trans
      ((congrArg nerveMapHetero.{w + 1, w, w + 1} h).trans
        (nerveMapHetero_comp_nerveMap.{w + 1, w, w + 1} U _).symm)

/-- The strict cocones in the homotopy coherent nerve come from the ordinary nerve. -/
lemma strictCocone_eq_smallCocone [SimplicialCategory C] (H : WithTerminal W ⥤ C)
    {Λ : SSet.{w + 1}} (ρ : Λ ⟶ nerve (AsSmall.{w + 1} W)) :
    strictCocone ρ (WithTerminal.map AsSmall.down ⋙ H) =
      join.map (ρ ≫ nerveMapHetero.{w + 1, w, w + 1}
        (AsSmall.down ⋙ ULift.upFunctor.{w, w, w + 1})) (𝟙 _) ≫ smallCocone H ≫ fromNerve C := by
  have h := congrArg (join.map ρ (𝟙 _) ≫ · ≫
    nerveMap (WithTerminal.map ULift.downFunctor.{w, w, w + 1} ⋙ H) ≫ fromNerve C)
      (joinWithTerminal_comp_nerveMapHetero (AsSmall.down ⋙ ULift.upFunctor.{w, w, w + 1} :
        AsSmall.{w + 1} W ⥤ _))
  have hT : WithTerminal.map (AsSmall.down : AsSmall.{w + 1} W ⥤ W) ⋙ H =
      WithTerminal.map (AsSmall.down ⋙ ULift.upFunctor.{w, w, w + 1}) ⋙
        WithTerminal.map ULift.downFunctor.{w, w, w + 1} ⋙ H := by
    refine Functor.hext (fun d ↦ by cases d <;> rfl) fun d d' f ↦ ?_
    cases d with
    | star => cases d' with
      | star => rfl
      | of d' => exact (WithTerminal.false_of_from_star f).elim
    | of d => cases d' <;> rfl
  refine Eq.trans ?_ (h.trans ?_)
  · rw [strictCocone, hT]
    refine congrArg (join.map ρ (𝟙 _) ≫ ·) ((congrArg (joinWithTerminal _ ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine Eq.trans ?_ (congrArg (fun t ↦ (fromNerve C).app n ((nerveMap
      (WithTerminal.map ULift.downFunctor.{w, w, w + 1} ⋙ H)).app n t))
        (nerveMapHetero_app.{w + 1, w, w + 1} _ s).symm)
    rfl
  · rw [smallCocone_eq, cocone_eq]
    simp only [← Category.assoc]
    rw [← join.map_comp, Category.comp_id]

end CategoryTheory.nerve

namespace SSet

open CategoryTheory.nerve SimplicialNerve

lemma isIso_nerveMapHetero_down_up (W : Type w) [SmallCategory W] :
    IsIso (nerveMapHetero.{w + 1, w, w + 1}
      ((AsSmall.down : AsSmall.{w + 1} W ⥤ W) ⋙ ULift.upFunctor.{w, w, w + 1})) :=
  ⟨nerveMapHetero.{w, w + 1, w + 1} (ULift.downFunctor.{w, w, w + 1} ⋙ AsSmall.up),
    nerveMapHetero_comp_nerveMapHetero.{w + 1, w, w + 1} _ _,
    nerveMapHetero_comp_nerveMapHetero.{w, w + 1, w + 1} _ _⟩

/-- The position of an object of the shape of spans. -/
private def spanVal (x : SpanShape.{w}) : Fin 3 := match x with
  | Option.none => 0
  | Option.some ⟨true⟩ => 1
  | Option.some ⟨false⟩ => 2

private lemma spanVal_injective : Function.Injective spanVal.{w} := by
  rintro (_ | ⟨_ | _⟩) (_ | ⟨_ | _⟩) h <;> first | rfl | (simp [spanVal] at h)

/-- The functor from the shape of spans to a linear order. -/
private def spanOrder : SpanShape.{w} ⥤ Fin 3 where
  obj := spanVal
  map {x y} f := homOfLE <| by
    change WidePushoutShape.Hom x y at f
    cases f with
    | id => exact le_rfl
    | init j => exact Fin.zero_le _

lemma isIso_of_span {ρ : (Λ[2, 0] : SSet.{w + 1}) ⟶
      nerve (AsSmall.{w + 1} SpanShape.{w})}
    (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, w}.to (AsSmall.up.obj (spanSome true)))))
    (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, w}.to (AsSmall.up.obj (spanSome false))))) :
    IsIso ρ := by
  let H : AsSmall.{w + 1} SpanShape.{w} ⥤ Fin 3 := AsSmall.down ⋙ spanOrder
  have : H.Faithful := ⟨fun _ ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
  have h (j : Bool) (i : Fin 3) (hi : i ≠ 0) (hj : ∀ k : Fin 2,
      ![spanVal.{w} none, spanVal.{w} (spanSome j)] k = i.succAbove k) :
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (isInitialSpan.{w, w}.to (AsSmall.up.obj (spanSome j)))) ≫ toStdSimplex H =
        horn.ι 0 i hi ≫ Λ[2, 0].ι := by
    refine Eq.trans ?_ (horn.ι_ι 0 i hi).symm
    refine SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun k ↦ ?_)
    refine Eq.trans ?_ (hj k)
    rw [SSet.yonedaEquiv_comp]
    refine (DFunLike.congr_fun (congrArg ((toStdSimplex H).app (op ⦋1⦌))
      (Equiv.apply_symm_apply _ _)) k).trans ((toStdSimplex_app_apply H _ k).trans ?_)
    fin_cases k <;> rfl
  refine isIso_of_horn₂₀ H (fun x y hxy ↦ ULift.down_injective (spanVal_injective hxy)) ?_ ?_ ?_
  · intro x y f h h'
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨f⟩ := f
    change WidePushoutShape.Hom x y at f
    cases f with
    | id => exact absurd (h.symm.trans h') (by decide)
    | init j => exact absurd h (by decide)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hρ₁)).trans (h true 2 _ (by decide))
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hρ₂)).trans (h false 1 _ (by decide))

private lemma mono_uliftFunctor_map {A B : SSet.{w}} (f : A ⟶ B) (hf : Mono f) :
    Mono (uliftFunctor.{w}.map f) := by
  rw [NatTrans.mono_iff_mono_app] at hf ⊢
  exact fun n ↦ (mono_iff_injective _).2
    (ULift.map_injective.2 ((mono_iff_injective _).1 (hf n)))

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{w}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  (L : ShapeMarked T ⥤ (saturated e).FullSubcategory)

/-- The functor from simplicial sets with marked cocones to the quasicategory of quasicategories
with `κ`-small colimits given by a saturated replacement. -/
noncomputable def replacementToRex : nerve (ShapeMarked T) ⟶ RexCardinal.{w, w} κ :=
  nerveMap (L ⋙ saturatedToRex e hκ hK) ≫ fromNerve _

lemma replacementToRex_eq : replacementToRex e hκ hK L =
    nerveMap (L ⋙ saturatedToRex e hκ hK) ≫ fromNerve _ := (rfl)

lemma smallCocone_comp_replacementToRex {W : Type w} [SmallCategory W]
    (H : WithTerminal W ⥤ ShapeMarked T) : smallCocone H ≫ replacementToRex e hκ hK L =
      smallCocone (H ⋙ L ⋙ saturatedToRex e hκ hK) ≫ fromNerve _ := by
  rw [replacementToRex, ← Category.assoc, smallCocone_eq, smallCocone_eq, cocone_comp_nerveMap]
  rfl

variable {L} (η : 𝟭 _ ⟶ L ⋙ (saturated e).ι) (hη : ∀ A, IsColimitCellular e (η.app A))

include η hη

/-- **Pushouts along monomorphisms** of simplicial sets with marked cocones give pushouts of
quasicategories with `κ`-small colimits. -/
theorem isColimitCocone_smallCocone_comp_replacementToRex_span
    {H : WithTerminal SpanShape.{w} ⥤ ShapeMarked T} (hH : IsColimit (WithTerminal.toCocone H))
    (hm : Mono (H.map (WithTerminal.incl.map (spanInit true))).right) :
    IsColimitCocone (smallCocone H ≫ replacementToRex e hκ hK L) := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_horn₂₀_span.{w, w}
  have h := isColimitCocone_strictCocone_replacement_span e hκ hK η hη hH
    (mono_uliftFunctor_map _ hm) hρ₁ hρ₂
  rw [liftDiagram] at h
  have h' := (congrArg IsColimitCocone
    (strictCocone_eq_smallCocone (H ⋙ L ⋙ saturatedToRex e hκ hK) ρ)).mp h
  have := isIso_of_span hρ₁ hρ₂
  have := isIso_nerveMapHetero_down_up SpanShape.{w}
  rw [smallCocone_comp_replacementToRex]
  exact (isColimitCocone_map_comp_iff _ _).1 h'

/-- **Coproducts** of simplicial sets with marked cocones give coproducts of quasicategories with
`κ`-small colimits. -/
theorem isColimitCocone_smallCocone_comp_replacementToRex_sigma {I₀ : Type w}
    {H : WithTerminal (Discrete I₀) ⥤ ShapeMarked T}
    (hH : IsColimit (WithTerminal.toCocone H)) :
    IsColimitCocone (smallCocone H ≫ replacementToRex e hκ hK L) := by
  let b : ULift.{w + 1} I₀ ≃ I₀ := Equiv.ulift
  let ρ : (∐ fun _ : ULift.{w + 1} I₀ ↦ (Δ[0] : SSet.{w + 1})) ⟶
      nerve (AsSmall.{w + 1} (Discrete I₀)) :=
    Sigma.desc fun i ↦ const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩))
  have hρ (i) : Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩)) :=
    Sigma.ι_comp_desc _ _
  have h := isColimitCocone_strictCocone_replacement_sigma e hκ hK η hη hH b hρ
  rw [liftDiagram] at h
  have h' := (congrArg IsColimitCocone
    (strictCocone_eq_smallCocone (H ⋙ L ⋙ saturatedToRex e hκ hK) ρ)).mp h
  have : IsDiscrete (AsSmall.{w + 1} (Discrete I₀)) :=
    { subsingleton _ _ := ⟨fun _ _ ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
      eq_of_hom f := ULift.down_injective (Discrete.ext (Discrete.eq_of_hom f.down)) }
  have : IsIso ρ := isIso_of_sigma (W := AsSmall.{w + 1} (Discrete I₀))
    (b.trans (discreteEquiv.symm.trans Equiv.ulift.symm)) hρ
  have := isIso_nerveMapHetero_down_up (Discrete I₀)
  rw [smallCocone_comp_replacementToRex]
  exact (isColimitCocone_map_comp_iff _ _).1 h'

end SSet
