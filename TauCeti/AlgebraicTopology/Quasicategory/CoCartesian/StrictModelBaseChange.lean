/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Base change of strict models

Consider a pullback square of simplicial sets with vertical maps `q' : E' ⟶ B'` and `q : E ⟶ B`,
where `q` is a coCartesian fibration, and a functor `F : C' ⥤ C` between small categories lying over
the map `b : B' ⟶ B`, by means of `φ' : N(C') ⟶ B'` and `φ : N(C) ⟶ B`. The coCartesian lifts of the
slices of `C` for `q` restrict to coCartesian lifts of the slices of `C'` for `q'`. We obtain a
natural transformation between the strict models, whose components are categorical equivalences,
since both models are equivalent to the fibres.

## Main definitions

* `SSet.coCartesianLifts.baseChange`
* `SSet.strictModelAlong.baseChange`

## Main results

* `SSet.strictModelAlong.isCategoricalEquivalence_baseChange_app`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.2.3 and §3.3.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {B E B' E' : SSet.{u}} {q : E ⟶ B} {q' : E' ⟶ B'} {a : E' ⟶ E} {b : B' ⟶ B}

namespace coCartesianLifts

variable {T T' : SSet.{u}} {φ : T ⟶ B} {φ' : T' ⟶ B'} (sq : IsPullback a q' q b) (j : T' ⟶ T)
  (h : j ≫ φ = φ' ≫ b)

/-- CoCartesian lifts of `φ` restrict to coCartesian lifts of `φ'` for the base change of `q`. -/
noncomputable def baseChange : (coCartesianLifts q φ : SSet) ⟶ coCartesianLifts q' φ' :=
  homEquiv.symm ⟨sq.lift (j ▷ _ ≫ universal q φ) (fst _ _ ≫ φ')
    (by rw [Category.assoc, universal_comp, whiskerRight_fst_assoc, h, Category.assoc]),
    sq.lift_snd _ _ _, fun s x y e ↦ .of_isPullback sq
      ((isCoCartesian_universal s (e.map j)).of_edge_eq (by
        rw [← Edge.map_comp, Edge.map_edge, ← Edge.map_comp, Edge.map_edge, Category.assoc,
          sq.lift_fst, lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id,
          Category.id_comp, comp_const]))⟩

@[reassoc]
lemma whiskerLeft_baseChange_universal :
    T' ◁ baseChange sq j h ≫ universal q' φ' ≫ a = j ▷ _ ≫ universal q φ := by
  rw [← Category.assoc, ← homEquiv_coe, baseChange, Equiv.apply_symm_apply]
  exact sq.lift_fst _ _ _

/-- The base change is compatible with evaluation. -/
lemma baseChange_comp_eval (t : T' _⦋0⦌) {s : B' _⦋0⦌} (ht : φ'.app _ t = s) :
    baseChange sq j h ≫ eval q' t ht ≫ (fiber.isoOfIsPullback sq s).hom =
      eval q (j.app _ t) (by rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply, ht]) := by
  have h' : baseChange sq j h ≫ lift (const t) (𝟙 _) =
      lift (const t) (𝟙 _) ≫ T' ◁ baseChange sq j h :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const, -const_comp]) (by simp)
  rw [← cancel_mono (fiber q (b.app _ s)).ι, Category.assoc, Category.assoc,
    fiber.isoOfIsPullback_hom_ι, eval_ι, eval_ι_assoc, reassoc_of% h',
    whiskerLeft_baseChange_universal, lift_whiskerRight_assoc, const_comp]

/-- Base changes are compatible with restrictions. -/
lemma restrict_comp_baseChange {S S' : SSet.{u}} {χ : S ⟶ B} {χ' : S' ⟶ B'} (i : S ⟶ T)
    (hi : i ≫ φ = χ) (i' : S' ⟶ T') (hi' : i' ≫ φ' = χ') (k : S' ⟶ S) (hk : k ≫ χ = χ' ≫ b)
    (w : k ≫ i = i' ≫ j) : restrict q i hi ≫ baseChange sq k hk =
      baseChange sq j h ≫ restrict q' i' hi' := by
  refine hom_ext (sq.hom_ext ?_ ?_)
  · simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerLeft_baseChange_universal,
      whiskerLeft_restrict_universal_assoc]
    rw [whisker_exchange_assoc, whiskerLeft_restrict_universal, whisker_exchange_assoc,
      whiskerLeft_baseChange_universal, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, w]
  · simp only [Category.assoc, universal_comp, whiskerLeft_fst_assoc]

end coCartesianLifts

private lemma _root_.CategoryTheory.Under.eqToHom_right_aux {C : Type u} [SmallCategory C] {c : C}
    {x y : Under c} (h : x = y) : (eqToHom h).right = eqToHom (congrArg (·.right) h) := by
  subst h
  rfl

namespace strictModelAlong

variable {C C' : Type u} [SmallCategory C] [SmallCategory C'] {φ : nerve C ⟶ B} {φ' : nerve C' ⟶ B'}
  (sq : IsPullback a q' q b) (F : C' ⥤ C) (h : nerveMap F ≫ φ = φ' ≫ b)

/-- The natural transformation from the restriction of the strict model along `φ` to the strict
model of the base change along `φ'`. -/
noncomputable def baseChange : F ⋙ strictModelAlong q φ ⟶ strictModelAlong q' φ' where
  app c := coCartesianLifts.baseChange sq (nerveMap (Under.post F))
    (show _ = (nerveMap (Under.forget c) ≫ φ') ≫ b by
      rw [Category.assoc, ← h]; rfl)
  naturality c c' f := by
    refine coCartesianLifts.restrict_comp_baseChange
      (φ := nerveMap (Under.forget (F.obj c)) ≫ φ) (φ' := nerveMap (Under.forget c) ≫ φ')
      (χ := nerveMap (Under.forget (F.obj c')) ≫ φ) (χ' := nerveMap (Under.forget c') ≫ φ') sq
      (nerveMap (Under.post F)) _ (nerveMap (Under.map (F.map f))) rfl (nerveMap (Under.map f)) rfl
      (nerveMap (Under.post F)) _ (congrArg nerveMap
        (?_ : Under.post F ⋙ Under.map (F.map f) = Under.map f ⋙ Under.post F))
    refine CategoryTheory.Functor.ext (fun g ↦ ?_) fun g g' k ↦ ?_
    · exact congrArg Under.mk (F.map_comp _ _).symm
    · ext
      simp [CategoryTheory.Under.eqToHom_right_aux]

/-- **Base change.** The strict models are equivalent. -/
theorem isCategoricalEquivalence_baseChange_app [Quasicategory B] [Quasicategory B']
    [CoCartesianFibration q] [CoCartesianFibration q'] (c : C') : QCat.IsCategoricalEquivalence
      (X := ⟨(strictModelAlong q φ).obj (F.obj c), inferInstance⟩)
      (Y := ⟨(strictModelAlong q' φ').obj c, inferInstance⟩)
        (ObjectProperty.homMk ((baseChange sq F h).app c)) := by
  have h₁ (t : (nerve (Under (F.obj c))) _⦋0⦌)
      (ht : t = nerveEquiv.symm (CategoryTheory.Under.mk (𝟙 _)))
      {b₀ : B _⦋0⦌} (ht' : (nerveMap (Under.forget (F.obj c)) ≫ φ).app (op ⦋0⦌) t = b₀) :
      (MorphismProperty.monomorphisms SSet.{u}).rlp (coCartesianLifts.eval q
        (φ := nerveMap (Under.forget (F.obj c)) ≫ φ) t ht') := by
    subst ht
    exact coCartesianLifts.rlp_eval (IsInitial.nerveContraction Under.mkIdInitial).h
      (IsInitial.nerveContraction Under.mkIdInitial).h₀
      (IsInitial.nerveContraction Under.mkIdInitial).h₁
      (IsInitial.lift_const_nerveContraction_h Under.mkIdInitial) _
  have h₂ := coCartesianLifts.baseChange_comp_eval (φ := nerveMap (Under.forget (F.obj c)) ≫ φ)
    (φ' := nerveMap (Under.forget c) ≫ φ') sq (nerveMap (Under.post F))
      (by rw [Category.assoc, ← h]; rfl) (nerveEquiv.symm (Under.mk (𝟙 c))) rfl
  have h₃ : (Under.post F).obj (Under.mk (𝟙 c)) = Under.mk (𝟙 (F.obj c)) :=
    congrArg CategoryTheory.Under.mk (F.map_id c)
  have h₅ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (eval q' φ' c ≫ (fiber.isoOfIsPullback sq _).hom) := by
    refine MorphismProperty.comp_mem _ _ _ (rlp_eval q' φ' c) ?_
    exact MorphismProperty.of_isIso _ _
  have h₆ := h₂.symm.subst (motive := fun f ↦ (MorphismProperty.monomorphisms SSet.{u}).rlp f)
    (h₁ _ ((nerveMap_app_nerveEquiv_symm (Under.post F) (Under.mk (𝟙 c))).trans
      (congrArg nerveEquiv.symm h₃)) _)
  refine .of_comp_right (Y := ⟨(strictModelAlong q' φ').obj c, inferInstance⟩)
    (Z := ⟨fiber q (b.app _ (φ'.app _ (nerveEquiv.symm c))), inferInstance⟩)
    (g := ObjectProperty.homMk (eval q' φ' c ≫ (fiber.isoOfIsPullback sq _).hom))
    (.of_rlp_monomorphisms h₅) (.of_rlp_monomorphisms ?_)
  exact h₆

end strictModelAlong

end SSet

end
