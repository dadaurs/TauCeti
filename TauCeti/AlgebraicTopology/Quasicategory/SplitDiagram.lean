/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.SplitSimplicialObject
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ULift

/-!
# Split simplicial objects of a quasicategory

A simplicial object of a quasicategory `C` is a map `p : N(Δᵒᵖ) ⟶ C`. It is *split* if it extends
along the inclusion `Δᵒᵖ ⟶ Δ_{-∞}ᵒᵖ` (`SSet.IsSplitSimplicialObject`). Here `Δ_{-∞}` is
`TauCeti.AugmentedSimplexCategory.BotPreserving`, the category of nonempty finite ordinals and
monotone maps that preserve the least element, and the inclusion adjoins a least element.

Split simplicial objects have a colimit, which every functor preserves, and a simplicial object that
is equivalent to a split one is split.

## Main definitions

* `SSet.simplicialShape`: the nerve of `Δᵒᵖ`.
* `SSet.IsSplitSimplicialObject`: split simplicial objects.

## Main results

* `SSet.simplicialShape.exists_cocone`: the absolute colimit cocone of the split shape.
* `SSet.IsSplitSimplicialObject.exists_isColimitCocone`.
* `SSet.IsSplitSimplicialObject.isColimitCocone_comp`.
* `SSet.IsSplitSimplicialObject.of_isEquivalence`.

## References

* J. Lurie, *Higher Algebra*, Definition 4.7.2.2 and Remarks 4.7.2.3 and 4.7.2.4.
-/

public section

universe u

open CategoryTheory Opposite Simplicial TauCeti.AugmentedSimplexCategory
  TauCeti.SimplexCategory

namespace SSet

/-- The shape of simplicial objects: the nerve of `Δᵒᵖ`, in the universe `u`. -/
abbrev simplicialShape : SSet.{u} := SSet.uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ)

/-- The shape of split simplicial objects: the nerve of `Δ_{-∞}ᵒᵖ`, in the universe `u`. -/
abbrev splitSimplicialShape : SSet.{u} := SSet.uliftFunctor.{u}.obj (nerve BotPreservingᵒᵖ)

/-- The inclusion of the shape of simplicial objects into the shape of split simplicial objects,
which adjoins a least element. -/
abbrev simplicialShape.toSplit : simplicialShape.{u} ⟶ splitSimplicialShape.{u} :=
  SSet.uliftFunctor.{u}.map
    (nerveMap (_root_.AugmentedSimplexCategory.inclusion ⋙ adjoinBot).op)

/-- A simplicial object `p` is *split* if it extends to the nerve of `Δ_{-∞}ᵒᵖ`. -/
def IsSplitSimplicialObject {C : SSet.{u}} (p : simplicialShape.{u} ⟶ C) : Prop :=
  ∃ S : splitSimplicialShape.{u} ⟶ C, simplicialShape.toSplit ≫ S = p

/-- The definition of split simplicial objects, unfolded. -/
lemma isSplitSimplicialObject_iff {C : SSet.{u}} (p : simplicialShape.{u} ⟶ C) :
    IsSplitSimplicialObject p ↔
      ∃ S : splitSimplicialShape.{u} ⟶ C, simplicialShape.toSplit ≫ S = p :=
  Iff.rfl

instance simplicialShape.mono_toSplit : Mono simplicialShape.toSplit.{u} := by
  have : Mono (nerveMap (_root_.AugmentedSimplexCategory.inclusion ⋙ adjoinBot).op) := by
    have : adjoinBot.Faithful := ⟨fun {X Y f g} h ↦ by
      refine _root_.AugmentedSimplexCategory.hom_ext (OrderHom.ext _ _ (funext fun i ↦ ?_))
      have h' := congrArg (fun k ↦ k.hom.toOrderHom i.succ) h
      exact Fin.succ_injective _ h'⟩
    exact Functor.mono_nerveMap _ fun a b h ↦ unop_injective
      (WithInitial.of.inj (adjoinBot_obj_bijective.1 (op_injective h)))
  infer_instance

namespace IsSplitSimplicialObject

variable {C D : SSet.{u}} {p : simplicialShape.{u} ⟶ C}

/-- Functors preserve split simplicial objects. -/
lemma comp (hp : IsSplitSimplicialObject p) (f : C ⟶ D) : IsSplitSimplicialObject (p ≫ f) := by
  obtain ⟨S, rfl⟩ := hp
  exact ⟨S ≫ f, (Category.assoc _ _ _).symm⟩

/-- Split simplicial objects have a colimit. -/
theorem exists_isColimitCocone [C.Quasicategory] (hp : IsSplitSimplicialObject p) :
    ∃ φ : join simplicialShape.{u} Δ[0] ⟶ C, join.inl _ _ ≫ φ = p ∧ IsColimitCocone φ := by
  obtain ⟨S, rfl⟩ := hp
  obtain ⟨c, -, hc⟩ := exists_isColimit_inclusion_comp_adjoinBot_op S
  exact ⟨(coslice.objEquiv c).val, (coslice.objEquiv c).property, (isColimitCocone_iff c).2 hc⟩

/-- In the shape of split simplicial objects, the cocone under the simplicial indices whose cone
point is the augmentation index is an absolute colimit cocone. -/
theorem _root_.SSet.simplicialShape.exists_cocone :
    ∃ φ : join simplicialShape.{u} Δ[0] ⟶ splitSimplicialShape.{u},
      join.inl _ _ ≫ φ = simplicialShape.toSplit ∧
      yonedaEquiv (join.inr _ _ ≫ φ) = (nerve BotPreservingᵒᵖ).uliftFunctorObjEquiv (op ⦋0⦌)
        (nerveEquiv.symm (op (adjoinBot.obj .star))) ∧
      ∀ ⦃E : SSet.{u}⦄ [E.Quasicategory] (T : splitSimplicialShape.{u} ⟶ E),
        IsColimitCocone (φ ≫ T) := by
  obtain ⟨c, hc, -⟩ := exists_isColimit_inclusion_comp_adjoinBot_op (𝟙 splitSimplicialShape.{u})
  let c' : (coslice simplicialShape.toSplit.{u}) _⦋0⦌ := coslice.objEquiv.symm
    ⟨(coslice.objEquiv c).val, (coslice.objEquiv c).property.trans (Category.comp_id _)⟩
  have hc' : (coslice.π _).app _ c' = (nerve BotPreservingᵒᵖ).uliftFunctorObjEquiv (op ⦋0⦌)
      (nerveEquiv.symm (op (adjoinBot.obj .star))) := by
    rw [coslice.π_app, Equiv.apply_symm_apply, ← coslice.π_app]
    exact hc
  refine ⟨(coslice.objEquiv c').val, (coslice.objEquiv c').property, ?_, fun E _ T ↦ ?_⟩
  · rw [← hc', coslice.π_app]
  · exact (isColimitCocone_comp_iff c' T (Category.id_comp _)).2
      (isColimit_map_inclusion_comp_adjoinBot_op T hc' _)

/-- Constant simplicial cocones are colimit cocones. -/
theorem _root_.SSet.simplicialShape.isColimitCocone_const [D.Quasicategory] (d : D _⦋0⦌) :
    IsColimitCocone (const d : join simplicialShape.{u} Δ[0] ⟶ D) := by
  obtain ⟨φ₀, -, -, h⟩ := simplicialShape.exists_cocone.{u}
  simpa using h (const d)

/-- Every functor preserves colimits of split simplicial objects. -/
theorem isColimitCocone_comp [C.Quasicategory] [D.Quasicategory]
    {φ : join simplicialShape.{u} Δ[0] ⟶ C} (hp : IsSplitSimplicialObject (join.inl _ _ ≫ φ))
    (hφ : IsColimitCocone φ) (f : C ⟶ D) : IsColimitCocone (φ ≫ f) := by
  obtain ⟨S, hS⟩ := hp
  obtain ⟨φ₀, hφ₀, -, h⟩ := simplicialShape.exists_cocone.{u}
  refine (h S).comp_of_comp hφ ?_ (by rw [Category.assoc]; exact h (S ≫ f))
  rw [← hS, ← Category.assoc, hφ₀]

/-- A simplicial object that is equivalent to a split one is split. -/
theorem of_isEquivalence [C.Quasicategory] {q : simplicialShape.{u} ⟶ C}
    (hp : IsSplitSimplicialObject p) (e : Edge ((ihomObj₀Equiv _ _).symm p)
      ((ihomObj₀Equiv _ _).symm q)) (he : e.IsEquivalence) : IsSplitSimplicialObject q := by
  obtain ⟨S, rfl⟩ := hp
  obtain ⟨S', -, -, hS'⟩ := exists_comp_eq_of_isEquivalence simplicialShape.toSplit S e he
  exact ⟨S', hS'⟩

end IsSplitSimplicialObject

end SSet
