/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Tensor
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CoproductRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseCriterion
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Modules without action over all finite pointed sets

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory and `A` a commutative algebra. The
pullback `SSet.modulesOver.bare A` of the family of the objects without action along the algebras
`A^n` is a second model of `X`: the evaluation at the module object is a trivial Kan fibration
`SSet.modulesOver.bare A ⟶ X` over `N(Fin_*)`.

## Main definitions

* `SSet.modulesOver.bare A`, `SSet.modulesOver.bareπ A`: the objects without action.
* `SSet.modulesOver.bareEval A`: the evaluation at the module object.

## Main results

* `SSet.modulesOver.rlp_bareEval`: the evaluation is a trivial Kan fibration.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.2.2.9.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite TauCeti TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

/-- The objects without action over the algebras `A^n`. -/
noncomputable def bare : SSet.{u} := pullback (restr q nullShape linear.{u}) (base A)

/-- The projection of the objects without action to `N(Fin_*)`. -/
noncomputable def bareπ : bare A ⟶ nerve FinPointed.{u} := pullback.snd _ _

/-- The inclusion in the family of the objects without action over all algebras. -/
noncomputable def bareι : bare A ⟶ moduleFamily q linear.{u} := pullback.fst _ _

lemma isPullback_bareι :
    IsPullback (bareι A) (bareπ A) (restr q nullShape linear.{u}) (base A) := .of_hasPullback _ _

/-- The evaluation at the module object. -/
noncomputable def bareEval : bare A ⟶ X := bareι A ≫ evalMod q

lemma bareEval_def : bareEval A = bareι A ≫ evalMod q := (rfl)

private lemma restr_π : restr q nullShape linear.{u} ≫ moduleFamily.π q (nullShape ⋙ linear) =
    moduleFamily.π q linear :=
  (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))

@[reassoc (attr := simp)]
lemma bareEval_comp : bareEval A ≫ q = bareπ A := by
  rw [bareEval, Category.assoc, evalMod_comp, ← restr_π, (isPullback_bareι A).w_assoc, base_π,
    Category.comp_id]

section Square

private abbrev Z : SSet.{u} := nerve FinPointed.{u}

private abbrev K : SSet.{u} := nerve (FinPointed.{u} × ULift.{u} Bool)

/-- The algebra part of the shape together with the module object. -/
private abbrev K' : SSet.{u} := FunctorToTypes.coprod Z.{u} Δ[0]

private abbrev j₁ : Z.{u} ⟶ K'.{u} := FunctorToTypes.coprod.inl

private abbrev j₂ : (Δ[0] : SSet.{u}) ⟶ K'.{u} := FunctorToTypes.coprod.inr

private abbrev j : K'.{u} ⟶ K.{u} :=
  FunctorToTypes.coprod.desc (nerveMap nullShape) (const modVertex)

private lemma j₁_j : j₁.{u} ≫ j = nerveMap nullShape := FunctorToTypes.coprod.desc_inl _ _

private lemma j₂_j : j₂.{u} ≫ j = const modVertex := FunctorToTypes.coprod.desc_inr _ _

private lemma null_ne_mod {n : SimplexCategoryᵒᵖ} (x : Z.{u}.obj n) {y : (Δ[0] : SSet.{u}).obj n}
    (h : (nerveMap nullShape).app n x = (const modVertex : _ ⟶ K.{u}).app n y) : False := by
  have h₁ := congrArg (fun g : ComposableArrows (FinPointed.{u} × ULift.{u} Bool) n.unop.len ↦
    (g.obj 0).2.down) h
  exact Bool.false_ne_true h₁.symm

private lemma isTerminalDeltaZero_subsingleton {n : SimplexCategoryᵒᵖ}
    (x y : (Δ[0] : SSet.{u}).obj n) : x = y := by
  obtain ⟨n⟩ := n
  obtain ⟨m, rfl⟩ : ∃ m, n = ⦋m⦌ := ⟨n.len, rfl⟩
  exact yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

private lemma mono_j : Mono j.{u} := by
  have (n : SimplexCategoryᵒᵖ) : Mono (j.{u}.app n) := by
    rw [mono_iff_injective]
    rintro (x | x) (y | y) h
    · exact congrArg _ ((mono_iff_injective ((nerveMap nullShape.{u}).app n)).1 inferInstance h)
    · exact (null_ne_mod x (y := y) h).elim
    · exact (null_ne_mod y (y := x) h.symm).elim
    · exact congrArg _ (isTerminalDeltaZero_subsingleton _ _)
  exact NatTrans.mono_of_mono_app _

/-- The marked edges of the shape. -/
private noncomputable def M' : Set (K'.{u} _⦋1⦌) := {e | j.app _ e ∈ inertEdges linear}

private lemma const_mem (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (const modVertex : _ ⟶ K.{u}).app _ e ∈ inertEdges linear := by
  rw [const_app_one]
  exact id_mem_inertEdges _ _

variable (q) in
/-- The restriction to the algebra and the module object. -/
private noncomputable abbrev r : moduleFamily q linear.{u} ⟶
    markedFamily q (j.{u} ▷ Z ≫ moduleShape linear) M' :=
  markedFamily.restr q j rfl fun _ h ↦ h

variable (q) in
private noncomputable abbrev r₁ : markedFamily q (j.{u} ▷ Z ≫ moduleShape linear) M' ⟶
    moduleFamily q (nullShape ⋙ linear.{u}) :=
  markedFamily.restr q j₁ rfl fun _ h ↦ h

variable (q) in
private noncomputable abbrev r₂ : markedFamily q (j.{u} ▷ Z ≫ moduleShape linear) M' ⟶
    markedFamily q (j₂.{u} ▷ Z ≫ j ▷ Z ≫ moduleShape linear) Set.univ :=
  markedFamily.restr q j₂ rfl fun e _ ↦ const_mem e

private lemma isPullback_r : IsPullback (r₂ q) (r₁ q) (markedFamily.ι q _ _ ≫ ihomFamily.π q _)
    (moduleFamily.π q (nullShape ⋙ linear.{u})) :=
  markedFamily.isPullback_restr_of_isColimit (FunctorToTypes.binaryCoproductColimit Z.{u} Δ[0])
    rfl rfl _ _ (by
      rintro (e | e) h
      · exact .inl ⟨e, h, rfl⟩
      · exact .inr ⟨e, Set.mem_univ _, rfl⟩)

private lemma shape_point : j₂.{u} ▷ Z ≫ j ▷ Z ≫ moduleShape linear = snd _ _ := by
  have h := congrArg (snd Δ[0] Z.{u} ≫ ·) lift_modVertex_moduleShape
  refine Eq.trans ?_ (h.trans (Category.comp_id _))
  rw [← comp_whiskerRight_assoc, j₂_j, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  refine congrArg (· ≫ _) ?_
  ext1 <;> simp

private lemma snd_comp : snd Δ[0] X ≫ q =
    Δ[0] ◁ q ≫ j₂.{u} ▷ Z ≫ j ▷ Z ≫ moduleShape linear := by
  rw [shape_point, whiskerLeft_snd]

variable [CoCartesianFibration q]

variable (q) in
/-- An object of `X` as a functor on the point. -/
private noncomputable def s : X ⟶
    markedFamily q (j₂.{u} ▷ Z ≫ j ▷ Z ≫ moduleShape linear) Set.univ :=
  have := quasicategory_of_innerFibration q
  markedFamily.lift q (snd _ _) snd_comp fun w k k' e _ ↦ by
    refine ((Edge.isEquivalence_id w).isCoCartesian q).of_edge_eq ?_
    rw [Edge.map_edge, lift_snd, const_app_one]

private lemma s_ι : s q ≫ markedFamily.ι q _ _ = ihomFamily.lift q (snd _ _) snd_comp :=
  markedFamily.lift_ι _ _ _ _

variable (q) in
private noncomputable abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)

variable (q) in
/-- The evaluation at the point. -/
private noncomputable abbrev s' :
    markedFamily q (j₂.{u} ▷ Z ≫ j ▷ Z ≫ moduleShape linear) Set.univ ⟶ X :=
  markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ pt

private lemma s_s' : s q ≫ s' q = 𝟙 _ := by
  rw [reassoc_of% (s_ι (q := q)), ihomFamily.comp_evalAt]
  have h : CartesianMonoidalCategory.lift (const pt) (ihomFamily.lift q (snd Δ[0] X) snd_comp) =
      CartesianMonoidalCategory.lift (const pt) (𝟙 _) ≫
        Δ[0] ◁ ihomFamily.lift q (snd Δ[0] X) snd_comp := by simp
  rw [h, Category.assoc, ihomFamily.whiskerLeft_lift_ev, lift_snd]

private lemma s'_s : s' q ≫ s q = 𝟙 _ := by
  have hs : (s' q ≫ s q) ≫ markedFamily.ι q _ _ =
      s' q ≫ ihomFamily.lift q (snd Δ[0] X) snd_comp := by rw [Category.assoc, s_ι]
  refine markedFamily.hom_ext ?_ ?_
  · have h : ihomFamily.evalAt q (j₂.{u} ▷ Z ≫ j ▷ Z ≫ moduleShape linear) pt ≫ q =
        ihomFamily.π q _ := by
      rw [ihomFamily.evalAt_eq, Category.assoc, ihomFamily.ev_comp]
      refine (congrArg (fun k ↦ _ ≫ _ ◁ _ ≫ k) shape_point).trans ?_
      rw [whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ihomFamily.π q _) hs).trans ?_)
    rw [Category.assoc, ihomFamily.lift_π, Category.id_comp, Category.assoc, h]
  · rw [hs, whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_snd,
      Category.id_comp]
    change _ ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ pt = _
    rw [ihomFamily.evalAt_eq]
    simp only [← Category.assoc]
    refine congrArg (· ≫ ihomFamily.ev q _) ?_
    ext1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

private instance : IsIso (s q) := ⟨s' q, s_s', s'_s⟩

private instance : IsIso (s' q) := ⟨s q, s'_s, s_s'⟩

private lemma isPullback_s : IsPullback (s q) q (markedFamily.ι q _ _ ≫ ihomFamily.π q _)
    (𝟙 Z.{u}) :=
  .of_horiz_isIso ⟨by rw [reassoc_of% (s_ι (q := q)), ihomFamily.lift_π, Category.comp_id]⟩

private lemma isPullback_bareEval : ∃ v, IsPullback (bareι A) (bareEval A) (r q) v := by
  let v := isPullback_r.lift (s q) (q ≫ base A) (by
    rw [reassoc_of% (s_ι (q := q)), ihomFamily.lift_π, Category.assoc, base_π, Category.comp_id])
  have hv₁ : v ≫ r₂ q = s q := isPullback_r.lift_fst _ _ _
  have hv₂ : v ≫ r₁ q = q ≫ base A := isPullback_r.lift_snd _ _ _
  have h₁ : IsPullback v q (r₁ q) (base A) := by
    refine IsPullback.of_right (h₁₂ := r₂ q) (h₂₂ := moduleFamily.π q _) ?_ hv₂ isPullback_r
    rw [hv₁, base_π]
    exact isPullback_s
  have hr : r q ≫ r₁ q = restr q nullShape linear := markedFamily.restr_restr _ _ j₁_j _ _ _ _ _ _
  refine ⟨v, IsPullback.of_bot (v₂₁ := q) (v₂₂ := r₁ q) (h₃₁ := base A) ?_ ?_ h₁⟩
  · rw [hr, bareEval_comp]
    exact isPullback_bareι A
  · refine isPullback_r.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hv₁, ← cancel_mono (s' q), Category.assoc,
        Category.assoc, Category.assoc, s_s', Category.comp_id, bareEval_def]
      refine congrArg (bareι A ≫ ·) ?_
      refine (congrArg (r q ≫ ·) (markedFamily.restr_evalAt j₂ rfl _ pt)).trans ?_
      refine (markedFamily.restr_evalAt j rfl _ _).trans ?_
      refine congrArg (fun k ↦ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k) ?_
      change (const modVertex : _ ⟶ K.{u}).app _ pt = _
      simp
    · rw [Category.assoc, Category.assoc, hr, hv₂, bareEval_comp_assoc, (isPullback_bareι A).w]

private lemma innerFibration_bareEval : InnerFibration (bareEval A) := by
  obtain ⟨v, hv⟩ := isPullback_bareEval A
  have := mono_j.{u}
  have : InnerFibration (r q) := markedFamily.innerFibration_restr _ _ _
  exact .of_isPullback hv

private lemma exists_eq_of_isEquivalence {y : (bare A) _⦋0⦌} {x₀ x : X _⦋0⦌} (e : Edge x₀ x)
    (he : e.IsEquivalence) (hy : (bareEval A).app _ y = x₀) :
    ∃ y', (bareEval A).app _ y' = x := by
  subst hy
  obtain ⟨v, hv⟩ := isPullback_bareEval A
  have := mono_j.{u}
  have : CategoricalFibration (r q) := markedFamily.categoricalFibration_restr _ _ _
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hv.w (op ⦋0⦌)) y
  let α := (e.map v).ofEq hw.symm rfl
  obtain ⟨g, e', -, he'⟩ := CategoricalFibration.exists_isEquivalence_lift
    (p := r q) ((bareι A).app _ y) α ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map v))
  have hg : yonedaEquiv.symm g ≫ r q = yonedaEquiv.symm x ≫ v := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (e'.map (r q)).tgt_eq.symm.trans ((congrArg
      (SimplicialObject.δ (markedFamily q (j.{u} ▷ Z ≫ moduleShape linear) M') 0) he').trans
        α.tgt_eq)
  refine ⟨yonedaEquiv (hv.lift _ _ hg), ?_⟩
  rw [← yonedaEquiv_comp, hv.lift_snd, Equiv.apply_symm_apply]

end Square

variable [SymmetricMonoidal q]

/-- The objects without action form a coCartesian fibration. -/
theorem coCartesianFibration_bareπ : CoCartesianFibration (bareπ A) := by
  have := coCartesianFibration_restr_nullShape q
  exact .of_isPullback (isPullback_bareι A)

/-- The underlying objects of coCartesian edges are coCartesian. -/
lemma isCoCartesian_map_bareEval {x y : (bare A) _⦋0⦌} {e : Edge x y}
    (he : e.IsCoCartesian (bareπ A)) : (e.map (bareEval A)).IsCoCartesian q := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_restr_nullShape q
  exact isCoCartesian_map_evalMod q
    ((Edge.isCoCartesian_iff_map_of_isPullback (isPullback_bareι A) e).1 he)

/-- **The objects without action over all finite pointed sets.** The evaluation at the module object
is a trivial Kan fibration from the objects without action over the algebras `A^n` to `C^⊗`. -/
theorem rlp_bareEval : (monomorphisms SSet.{u}).rlp (bareEval A) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_bareπ A
  have := innerFibration_bareEval A
  have hf (n : Z.{u} _⦋0⦌) : fiber.map (bareEval A) (bareEval_comp A) n =
      (fiber.isoOfIsPullback (isPullback_bareι A) n).hom ≫
        evalFiber q _ (moduleShape_base A n) := by
    rw [← cancel_mono (fiber q n).ι, fiber.map_ι, Category.assoc, evalFiber_ι,
      fiber.isoOfIsPullback_hom_ι_assoc, bareEval_def]
  have he (n : Z.{u} _⦋0⦌) : QCat.IsCategoricalEquivalence
      (X := ⟨(fiber (bareπ A) n : SSet), inferInstance⟩)
      (Y := ⟨(fiber q n : SSet), inferInstance⟩)
      (ObjectProperty.homMk (fiber.map (bareEval A) (bareEval_comp A) n)) := by
    let i := fiber.isoOfIsPullback (isPullback_bareι A) n
    let i' : (⟨(fiber (bareπ A) n : SSet), inferInstance⟩ : QCat.{u}) ≅
        ⟨(fiber (restr q nullShape linear.{u}) ((base A).app _ n) : SSet), inferInstance⟩ :=
      ObjectProperty.isoMk _ i
    refine (congrArg QCat.IsCategoricalEquivalence ?_).mpr
      ((QCat.IsCategoricalEquivalence.of_isIso i'.hom).comp
        (isCategoricalEquivalence_evalFiber q (moduleShape_base A n)))
    ext1
    exact hf n
  refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_fiber_map (bareEval A) (bareEval_comp A)
    (fun _ _ _ h ↦ isCoCartesian_map_bareEval A h)
    (fun n x y ↦ (he n).isWeakHomotopyEquivalence_rightMappingSpace_map x y) fun x ↦ ?_
  obtain ⟨y, e, h⟩ := (he (q.app _ x)).exists_isEquivalence 
    (⟨x, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp)⟩ : (fiber q (q.app _ x) : SSet) _⦋0⦌)
  exact exists_eq_of_isEquivalence A (y := y.val) (e.map (fiber q _).ι) (h.map _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fiber.map_ι (bareEval A) (bareEval_comp A) (q.app _ x)) _) y).symm

end SSet.modulesOver
