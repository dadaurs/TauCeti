/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyPushforward
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalPushforward
import TauCeti.CategoryTheory.Category.Pointed.MarkedDecomposition
import TauCeti.CategoryTheory.Category.Pointed.MarkedTwo

/-!
# The underlying object of a free module

Let `A` be an algebra in a symmetric monoidal quasicategory `C`. The underlying object of the free
module over `A` on an object `M` is `A ⊗ M`. We express this by the family of the objects `(A, M)`
over `⟨2⟩`: its pushforward along the fold map is the underlying object of the free module. If the
tensor product of `C` preserves colimits in each variable, it follows that the monad on `C` given by
the free modules over `A` preserves colimits.

## Main definitions

* `SSet.moduleFamily.algebraObject`: the underlying object of an algebra.
* `SSet.moduleFamily.pairFamily`: the family of the objects `(A, M)` over `⟨2⟩`.

## Main results

* `SSet.moduleFamily.isCoCartesianPushforward_pairFamily_fold`: the free module on `M` has
  underlying object `A ⊗ M`.
* `SSet.moduleFamily.preservesColimitsOfShapes_underlying`: the monad of the free modules preserves
  colimits.

## References

* J. Lurie, *Higher Algebra*, Corollaries 4.2.3.5 and 4.2.4.8.
-/

public section

universe w' u

open CategoryTheory Limits Simplicial MonoidalCategory TauCeti MarkedFinPointed SSet.QCat Opposite

namespace SSet.moduleFamily

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})
  (A : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌)

/-- The vertex of the shape of the objects without action given by `⟨2⟩` with a marked element. -/
abbrev pairVertex : (nerve (FinPointed.{u} × ULift.{u} Bool)) _⦋0⦌ :=
  nerveEquiv.symm (.mk 1, .up false)

/-- The vertex of the shape of the objects without action given by `⟨1⟩` marked at the basepoint. -/
abbrev algVertex : (nerve (FinPointed.{u} × ULift.{u} Bool)) _⦋0⦌ :=
  nerveEquiv.symm (.mk 1, .up true)

/-- The family of the pairs `(A, M)`, where `M` is an object without action over the algebra `A`. -/
noncomputable def pairFamily : (fiber (restr q nullShape linear.{u}) A : SSet) ⟶ X :=
  (fiber (restr q nullShape linear.{u}) A).ι ≫ markedFamily.ι q _ _ ≫
    ihomFamily.evalAt q _ pairVertex

variable {q A}

lemma moduleShape_modVertex_eq
    (hA : (π q (nullShape ⋙ linear.{u})).app _ A = (FinPointed.mk 1).vertex) :
    (moduleShape linear.{u}).app _ (modVertex, (π q (nullShape ⋙ linear.{u})).app _ A) =
      (FinPointed.mk 1).vertex := by
  rw [hA]
  exact nerveEquiv.injective rfl

variable (hA : (π q (nullShape ⋙ linear.{u})).app _ A = (FinPointed.mk 1).vertex)

include hA in
private lemma app_evalAt_eq : q.app _ ((markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
    (FinPointed.mk 1).vertex).app _ A) = (FinPointed.mk 1).vertex := by
  have h : (markedFamily.ι q (moduleShape (nullShape ⋙ linear.{u})) (inertEdges _) ≫
      ihomFamily.evalAt q _ (FinPointed.mk 1).vertex) ≫ q =
        CartesianMonoidalCategory.lift (const (FinPointed.mk 1).vertex) (π q _) ≫
          moduleShape (nullShape ⋙ linear.{u}) := by
    rw [ihomFamily.comp_evalAt, Category.assoc, ihomFamily.ev_comp,
      CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) A).trans ?_
  have hc : (const (FinPointed.mk 1).vertex : moduleFamily q (nullShape ⋙ linear.{u}) ⟶ _).app
      (op ⦋0⦌) A = (FinPointed.mk 1).vertex := by simp [const]
  have h' : (CartesianMonoidalCategory.lift (const (FinPointed.mk 1).vertex)
      (π q (nullShape ⋙ linear.{u}))).app (op ⦋0⦌) A =
        ((FinPointed.mk 1).vertex, (FinPointed.mk 1).vertex) :=
    Prod.ext hc hA
  exact (congrArg ((moduleShape (nullShape ⋙ linear.{u})).app (op ⦋0⦌)) h').trans
    (nerveEquiv.injective rfl)

/-- The underlying object of an algebra. -/
noncomputable def algebraObject : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ :=
  fiber.basePoint q (app_evalAt_eq hA)

include hA in
private lemma fiber_ι_π : (fiber (restr q nullShape linear.{u}) A).ι ≫ π q linear =
    const (FinPointed.mk 1).vertex := by
  have h : restr q nullShape linear.{u} ≫ π q _ = π q linear :=
    (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))
  rw [← h, fiber.ι_comp_assoc, const_comp, hA]

private lemma moduleShape_edge {x y : FinPointed.{u} × ULift.{u} Bool} (f : x ⟶ y) :
    (moduleShape linear.{u}).app _ ((nerve.edgeMk f).edge,
      (nerve FinPointed.{u}).σ 0 (FinPointed.mk 1).vertex) =
        (nerve.edgeMk (FinPointed.smash.map (X := ((linear.obj x).carrier, .mk 1))
          (Y := ((linear.obj y).carrier, .mk 1)) ((linear.map f).hom, 𝟙 _))).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

variable [SymmetricMonoidal q]

omit [SymmetricMonoidal q] in
/-- The first component of the pairs is the algebra. -/
theorem isCoCartesianPushforward_pairFamily_zero : IsCoCartesianPushforward q
    (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (0 : Fin 2))) (pairFamily q A)
      (const (algebraObject hA)) := by
  refine markedFamily.isCoCartesianPushforward_evalAt (fiber (restr q nullShape linear.{u}) A).ι
    (fiber_ι_π hA) (k' := algVertex) (nerve.edgeMk toNull) ?_ _ ?_ _ ?_
  · exact (isInert_linear_map_iff toNull).2 isInert_toNull
  · refine (moduleShape_edge toNull).trans ?_
    exact congrArg (fun f ↦ (nerve.edgeMk f).edge) smash_linear_map_toNull
  · have h : restr q nullShape linear.{u} ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
        (FinPointed.mk 1).vertex = markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
          algVertex :=
      (markedFamily.restr_evalAt _ _ _ _).trans
        (congrArg (fun k ↦ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k)
          (nerveEquiv.injective rfl))
    rw [← h, fiber.ι_comp_assoc, const_comp, const_comp]
    exact congrArg const (fiber.ι_app_basePoint q (app_evalAt_eq hA))

omit [SymmetricMonoidal q] in
/-- The second component of the pairs is the underlying object. -/
theorem isCoCartesianPushforward_pairFamily_one : IsCoCartesianPushforward q
    (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (1 : Fin 2))) (pairFamily q A)
      (evalFiber q A (moduleShape_modVertex_eq hA)) := by
  refine markedFamily.isCoCartesianPushforward_evalAt (fiber (restr q nullShape linear.{u}) A).ι
    (fiber_ι_π hA) (k' := modVertex) (nerve.edgeMk toMod) ?_ _ ?_ _ ?_
  · exact (isInert_linear_map_iff toMod).2 isInert_toMod
  · refine (moduleShape_edge toMod).trans ?_
    exact congrArg (fun f ↦ (nerve.edgeMk f).edge) smash_linear_map_toMod
  · exact evalFiber_ι q A _

/-- The set `{m}` marked at `m`, as a vertex. -/
abbrev modObject : (nerve MarkedFinPointed.{u}) _⦋0⦌ :=
  nerveEquiv.symm (mod (.mk 0))

/-- The counit of the adjunction which forgets the marked point, at the set `{m}`. -/
lemma linearAdjunction_counit_component_edge :
    (linearAdjunction.{u}.nerveCoreflection.counit.component modObject).edge =
      (nerve.edgeMk (linearAdjunction.counit.app (mod (.mk 0)))).edge := by
  rw [← NatTrans.nerveHomotopy_h_app_verticalEdge, Homotopy.component_edge,
    Adjunction.nerveCoreflection_counit_h]
  exact (yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv_lift_const_id _))

/-- **The underlying object of a free module.** The underlying object of the free module over `A` on
`M` is the pushforward of the pair `(A, M)` along the fold map. -/
theorem isCoCartesianPushforward_pairFamily_fold (c : UnitalCleavage q) :
    IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 2))) (pairFamily q A)
      (freeFiber A c ≫ underlying q A (moduleShape_modVertex_eq hA)) := by
  have hR : linearAdjunction.{u}.nerveCoreflection.right.app _ modObject = pairVertex := by
    rw [Adjunction.nerveCoreflection_right]
    exact nerveEquiv.injective rfl
  have h := linearAdjunction.nerveCoreflection.isCoCartesianPushforward_freeFunctor_evalAt c
    (moduleShape (𝟭 MarkedFinPointed.{u}))
    ((fiber (restr q nullShape linear.{u}) A).ι ≫ markedFamily.ι q _ _)
    ((Category.assoc _ _ _).trans (fiber_ι_π hA)) modObject
    (nerve.edgeMk (FinPointed.fold (.mk 2))) ?_
    (freeFiber A c ≫ underlying q A (moduleShape_modVertex_eq hA)) ?_
  · rw [hR] at h
    have e : ((fiber (restr q nullShape linear.{u}) A).ι ≫ markedFamily.ι q _ _) ≫
        ihomFamily.evalAt q _ pairVertex = pairFamily q A := Category.assoc _ _ _
    exact e ▸ h
  · rw [linearAdjunction_counit_component_edge]
    refine Eq.trans ?_ (congrArg (fun f ↦ (nerve.edgeMk f).edge) smash_linearAdjunction_counit)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  · have h₁ : forgetAction q ≫ evalMod q = markedFamily.ι q _ _ ≫
        ihomFamily.evalAt q _ modObject :=
      (markedFamily.restr_evalAt _ _ _ _).trans
        (congrArg (fun k ↦ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k)
          (nerveEquiv.injective rfl))
    refine ((Category.assoc _ _ _).trans
      (congrArg (freeFiber A c ≫ ·) (underlying_ι q A _))).trans ?_
    rw [freeFiber_ι_assoc, h₁, reassoc_of% freeAdjunction_left_ι c]
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

/-- **The monad of the free modules preserves colimits.** If the tensor product preserves colimits
of the shapes `K` in each variable, then so does the functor which sends an object to the underlying
object of the free module over `A`. -/
theorem preservesColimitsOfShapes_underlying {ι : Type w'} {K : ι → SSet.{u}}
    (hK : PreservesTensorColimits K q) (c : UnitalCleavage q)
    {F : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ fiber (toAlgebra q) A}
    (hF : EquivalentFunctors (evalFiber q A (moduleShape_modVertex_eq hA) ≫ F) (freeFiber A c)) :
    PreservesColimitsOfShapes K (F ≫ underlying q A (moduleShape_modVertex_eq hA)) := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  let ev := evalFiber q A (moduleShape_modVertex_eq hA)
  obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := hK (algebraObject hA)
  have h : EquivalentFunctors (ev ≫ t)
      (freeFiber A c ≫ underlying q A (moduleShape_modVertex_eq hA)) := by
    refine hq.equivalentFunctors_of_pushforwards (n := .mk 2) (s := ev ≫ s)
      (s' := pairFamily q A) (g := ![const (algebraObject hA), ev])
      (g' := ![const (algebraObject hA), ev]) ?_ ?_ (fun _ ↦ .refl _) ?_ ?_
      (FinPointed.fold (.mk 2)) (h₂.precomp ev) (isCoCartesianPushforward_pairFamily_fold hA c)
    · intro i
      fin_cases i
      · exact (comp_const ev (algebraObject hA)) ▸ h₀.precomp ev
      · exact (Category.comp_id ev) ▸ h₁.precomp ev
    · intro i
      fin_cases i
      · exact isCoCartesianPushforward_pairFamily_zero hA
      · exact isCoCartesianPushforward_pairFamily_one hA
    · exact (h₂.precomp ev).comp_eq
    · exact (isCoCartesianPushforward_pairFamily_fold hA c).comp_eq
  have h' : EquivalentFunctors (F ≫ underlying q A (moduleShape_modVertex_eq hA)) t := by
    obtain ⟨l, -, hl⟩ := (isCategoricalEquivalence_evalFiber q
      (moduleShape_modVertex_eq hA)).exists_equivalentFunctors
    have key (g : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ fiber q (FinPointed.mk 1).vertex) :
        EquivalentFunctors (l ≫ ev ≫ g) g := by
      rw [← Category.assoc]
      exact (hl.comp_right g).trans (.of_eq (Category.id_comp g))
    have h₃ := hF.comp_right (underlying q A (moduleShape_modVertex_eq hA))
    rw [Category.assoc] at h₃
    exact (key _).symm.trans (((h₃.trans h.symm).comp_left l).trans (key t))
  exact (h'.preservesColimitsOfShapes_iff K).2 ht

end SSet.moduleFamily
