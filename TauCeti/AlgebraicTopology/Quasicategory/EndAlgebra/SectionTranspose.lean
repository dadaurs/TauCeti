/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.LiftBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition

/-!
# Functors to coherent sections and families of functors

Let `X` be a strict family of symmetric monoidal quasicategories `D_t^⊗`, for `t` in a category `T`,
and let `Γ` be the symmetric monoidal quasicategory of its coherent sections. A symmetric monoidal
functor `G : Y ⟶ Γ` gives a functor `G'` of coCartesian fibrations over `N(Fin_* × T)` from the
constant family with value `Y` to the unstraightening of `X`. We define `G'`, and a functor from
lifts to `Γ` to lifts to the unstraightening of `X`, which carries composition with `G` to
composition with `G'`.

## Main definitions and results

* `SSet.sectionMonoid.evaluation X`: the evaluation map `N(T) × Γ ⟶ ∫ X`.
* `SSet.sectionMonoid.transpose sq G`: the functor `G'`.
* `SSet.sectionMonoid.transposeLift`: the functor on lifts.
* `SSet.sectionMonoid.arrow_transposeLift_push`: the compatibility.
* `SSet.sectionMonoid.transpose_sectionFunctor`: the transpose of `c ↦ (t ↦ f_t c)` is `f`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

variable {T : Type u} [SmallCategory T]

variable (T) in
/-- The constant family with value `Y`, as a pullback. -/
lemma isPullback_constant {Y : SSet.{u}} (y : Y ⟶ nerve FinPointed.{u}) :
    IsPullback (snd (nerve T) Y) (nerve T ◁ y ≫ sectionBase T) y
      (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)) := by
  have h : sectionBase T ≫ nerveMap (CategoryTheory.Prod.snd FinPointed.{u} T) = fst _ _ := by
    rw [sectionBase_def, ← nerve.prodIso_hom_snd, Category.assoc, Iso.inv_hom_id_assoc,
      braiding_hom_snd]
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun c ↦ CartesianMonoidalCategory.lift (c.snd ≫ nerveMap (CategoryTheory.Prod.snd _ _)) c.fst)
    (fun c ↦ lift_snd _ _) (fun c ↦ ?_) fun c m h₁ h₂ ↦ ?_)
  · rw [← cancel_mono (nerve.prodIso FinPointed.{u} T).hom]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, nerve.prodIso_hom_fst, sectionBase_fst,
        whiskerLeft_snd, lift_snd_assoc, Category.assoc, nerve.prodIso_hom_fst, c.condition]
    · rw [Category.assoc, Category.assoc, Category.assoc, nerve.prodIso_hom_snd, h,
        whiskerLeft_fst, lift_fst, Category.assoc, nerve.prodIso_hom_snd]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, ← h₂, Category.assoc, Category.assoc, h, whiskerLeft_fst]
    · rw [h₁, lift_snd]

namespace sectionMonoid

variable (X : FinPointed.{u} × T ⥤ SSet.{u})

/-- The evaluation of coherent sections. -/
noncomputable def evaluation : nerve T ⊗ sectionMonoid X ⟶ X.weightedNerve :=
  nerve T ◁ markedFamily.ι _ _ _ ≫ ihomFamily.ev _ _

@[reassoc]
lemma evaluation_π : evaluation X ≫ weightedNerve.π X =
    nerve T ◁ sectionMonoid.π X ≫ sectionBase T := by
  rw [evaluation, Category.assoc, ihomFamily.ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The value of the evaluation on a family of coherent sections. -/
lemma whiskerLeft_evaluation {W : SSet.{u}} (a : W ⟶ sectionMonoid X) :
    nerve T ◁ a ≫ evaluation X = nerve T ◁ (a ≫ markedFamily.ι _ _ _) ≫ ihomFamily.ev _ _ := by
  rw [evaluation, MonoidalCategory.whiskerLeft_comp_assoc]

/-- The value of the evaluation on a map to the product. -/
@[reassoc]
lemma lift_evaluation {W : SSet.{u}} (k : W ⟶ nerve T) (a : W ⟶ sectionMonoid X) :
    CartesianMonoidalCategory.lift k a ≫ evaluation X =
      CartesianMonoidalCategory.lift k (a ≫ markedFamily.ι _ _ _) ≫ ihomFamily.ev _ _ := by
  rw [evaluation, lift_whiskerLeft_assoc]

variable {X} [∀ l, Quasicategory (X.obj l)]

/-- The evaluation of a coCartesian edge of coherent sections is coCartesian. -/
lemma isCoCartesian_map_evaluation {t t' : (nerve T) _⦋0⦌} {a b : (sectionMonoid X) _⦋0⦌}
    (h : Edge t t') (e : Edge a b) (he : e.IsCoCartesian (sectionMonoid.π X)) :
    ((h.tensor e).map (evaluation X)).IsCoCartesian (weightedNerve.π X) := by
  refine Edge.IsCoCartesian.of_compStruct ?_ ?_
    (((Edge.CompStruct.idComp h).tensor (.compId e)).map (evaluation X))
  · refine ((markedFamily.isCoCartesian_iff_forall_evalAt e).1 he t).of_edge_eq ?_
    exact (congrArg (fun F ↦ F.app (op ⦋1⦌) (e.map (markedFamily.ι _ _ _)).edge)
      (ihomFamily.evalAt_eq (weightedNerve.π X) (sectionBase T) t)).trans
        (congrArg ((ihomFamily.ev _ _).app _) (lift_const_id_app_one t _))
  · exact ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
      b.property) h (Set.mem_univ _)

variable {Y Y' : SSet.{u}} {y : Y ⟶ nerve FinPointed.{u}} [CoCartesianFibration y]
  {s : Y' ⟶ Y}
  {y' : Y' ⟶ nerve (FinPointed.{u} × T)}
  (sq : IsPullback s y' y (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)))

/-- **The family of functors given by a functor to coherent sections.** Here `Y'` is the constant
family with value `Y`. -/
noncomputable def transpose (G : CoCartesianFunctor y (sectionMonoid.π X)) :
    CoCartesianFunctor y' (weightedNerve.π X) where
  hom := (isPullback_constant T (sectionMonoid.π X)).lift (s ≫ G.hom) y'
    (by rw [Category.assoc, G.hom_comp, sq.w]) ≫ evaluation X
  hom_comp := by rw [Category.assoc, evaluation_π, IsPullback.lift_snd]
  isCoCartesian_map e he := by
    let l := (isPullback_constant T (sectionMonoid.π X)).lift (s ≫ G.hom) y'
      (by rw [Category.assoc, G.hom_comp, sq.w])
    have hl : l ≫ snd _ _ = s ≫ G.hom := IsPullback.lift_fst _ _ _ _
    have h : ((e.map l).map (snd _ _)).IsCoCartesian (sectionMonoid.π X) :=
      (G.isCoCartesian_map _ ((Edge.isCoCartesian_iff_map_of_isPullback sq e).1 he)).of_edge_eq
        (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) hl).symm
    exact (isCoCartesian_map_evaluation ((e.map l).map (fst _ _)) _ h).of_edge_eq rfl

lemma transpose_hom (G : CoCartesianFunctor y (sectionMonoid.π X)) : (transpose sq G).hom =
    (isPullback_constant T (sectionMonoid.π X)).lift (s ≫ G.hom) y'
      (by rw [Category.assoc, G.hom_comp, sq.w]) ≫ evaluation X := (rfl)

section Lift

variable {K K' : SSet.{u}} {r : K ⟶ nerve FinPointed.{u}} {r' : K' ⟶ nerve (FinPointed.{u} × T)}
  (i : K' ⟶ K) (h : i ≫ r = r' ≫ nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T))

variable (X) in
omit [∀ l, Quasicategory (X.obj l)] in
/-- **The family of lifts given by a lift to coherent sections.** -/
@[expose]
noncomputable def transposeLift :
    LiftCategory (sectionMonoid.π X) r ⥤ LiftCategory (weightedNerve.π X) r' :=
  LiftCategory.baseChange (isPullback_constant T (sectionMonoid.π X)) i h ⋙
    LiftCategory.push (evaluation X) (evaluation_π X) r'

/-- **Transposition carries composition with `G` to composition with its transpose.** -/
lemma arrow_transposeLift_push (G : CoCartesianFunctor y (sectionMonoid.π X))
    {a b : LiftCategory y r} (φ : a ⟶ b) :
    Arrow.mk ((transposeLift X i h).map ((LiftCategory.push G.hom G.hom_comp r).map φ)) =
      Arrow.mk ((LiftCategory.push (transpose sq G).hom (transpose sq G).hom_comp r').map
        ((LiftCategory.baseChange sq i h).map φ)) := by
  let l := (isPullback_constant T (sectionMonoid.π X)).lift (s ≫ G.hom) y'
      (by rw [Category.assoc, G.hom_comp, sq.w])
  have := InnerFibration.of_isPullback sq
  refine (Functor.arrow_map_eq (LiftCategory.push (evaluation X) (evaluation_π X) r')
    (LiftCategory.arrow_push_baseChange sq i h (isPullback_constant T (sectionMonoid.π X)) G.hom
      G.hom_comp l (IsPullback.lift_snd _ _ _ _) (IsPullback.lift_fst _ _ _ _) φ)).trans ?_
  exact congrArg Arrow.mk (LiftCategory.push_map_push_map l _ (evaluation X) _ _)

end Lift

end sectionMonoid

end SSet
