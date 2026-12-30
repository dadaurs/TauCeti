/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeTensor
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.OverAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFunctor
import TauCeti.CategoryTheory.Category.Pointed.SmashUnit

/-!
# Free modules and tensor products

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C`. The functor which sends
an object of `C` to the free module over `A` is compatible with tensor products: the free module on
`c ⊗ d` is the tensor product over `A` of the free modules on `c` and `d`, and the free module on
the unit is the unit. We state this for the pushforwards along all maps of finite pointed sets.

## Main results

* `SSet.moduleFamily.evalMod_comp`: the module object of an object without action over `⟨n⟩` lies
  over `⟨n⟩`.
* `SSet.moduleFamily.coCartesianFibration_restr_nullShape`: the objects without action form a
  coCartesian fibration over the algebras.
* `SSet.modulesOver.exists_free`: free modules are compatible with tensor products.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.5.3.1 and Corollary 4.2.4.8.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

namespace moduleFamily

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The shape of the modules is the identity on the module object. -/
lemma lift_modVertex_moduleShape :
    CartesianMonoidalCategory.lift (const modVertex) (𝟙 (nerve FinPointed.{u})) ≫
      moduleShape linear.{u} = 𝟙 _ := by
  refine Eq.trans ?_ ((congrArg nerveMap FinPointed.sectR_smash).trans (TauCeti.nerveMap_id _))
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j f ↦ ?_
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change FinPointed.smash.map ((linear.map (𝟙 (FinPointed.mk 0, ULift.up false))).hom, x.map f) =
    FinPointed.smash.map (X := (FinPointed.mk 1, x.obj i)) (Y := (FinPointed.mk 1, x.obj j))
      (𝟙 _, x.map f)
  rw [linear.map_id]
  rfl

lemma moduleShape_app_modVertex (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (moduleShape linear.{u}).app _ (modVertex, n) = n := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app lift_modVertex_moduleShape (op ⦋0⦌)) n
  refine Eq.trans (congrArg ((moduleShape linear.{u}).app (op ⦋0⦌)) (Prod.ext ?_ rfl)) h
  simp

/-- The module object of an object without action over `⟨n⟩` lies over `⟨n⟩`. -/
@[reassoc]
lemma evalMod_comp : evalMod q ≫ q = π q linear.{u} := by
  have h₀ : ihomFamily.evalAt q (moduleShape linear.{u}) modVertex ≫ q =
      CartesianMonoidalCategory.lift (const modVertex) (ihomFamily.π q (moduleShape linear)) ≫
        moduleShape linear := by
    rw [ihomFamily.evalAt_eq, Category.assoc, ihomFamily.ev_comp,
      CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp]
  have h : CartesianMonoidalCategory.lift (const modVertex) (ihomFamily.π q (moduleShape linear)) =
      ihomFamily.π q (moduleShape linear) ≫
        CartesianMonoidalCategory.lift (const modVertex) (𝟙 _) := by
    rw [comp_lift, comp_const, Category.comp_id]
  refine (Category.assoc _ _ _).trans (congrArg (markedFamily.ι q _ _ ≫ ·) (h₀.trans
    ((congrArg (· ≫ moduleShape linear) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) lift_modVertex_moduleShape).trans
      (Category.comp_id _))))))

variable [SymmetricMonoidal q]

/-- The objects without action form a coCartesian fibration over the algebras. -/
theorem coCartesianFibration_restr_nullShape :
    CoCartesianFibration (restr q nullShape linear.{u}) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : InnerFibration (restr q nullShape linear.{u}) :=
    markedFamily.innerFibration_restr (nerveMap nullShape) (moduleShape_comp nullShape linear) _
  exact ⟨fun {G A'} e ↦ by
    obtain ⟨G', φ, hφ, h⟩ := exists_edge_restr_nullShape_eq q e
    exact ⟨G', φ, isCoCartesian_restr_nullShape q φ hφ, h⟩⟩

/-- The module object of a coCartesian edge of objects without action is coCartesian. -/
lemma isCoCartesian_map_evalMod {G G' : (moduleFamily q linear.{u}) _⦋0⦌} {φ : Edge G G'}
    (hφ : φ.IsCoCartesian (restr q nullShape linear)) : (φ.map (evalMod q)).IsCoCartesian q := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_restr_nullShape q
  obtain ⟨G'', ψ, hψ, h⟩ := exists_edge_restr_nullShape_eq q (φ.map (restr q nullShape linear))
  exact hφ.map_of_same_base (isCoCartesian_restr_nullShape q ψ hψ) hψ h

end moduleFamily

namespace modulesOver

open moduleFamily

variable {X W : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]
  (A : (commAlgebras q : SSet) _⦋0⦌)

/-- The algebras `A^n` in the family of algebras. -/
noncomputable abbrev base : nerve FinPointed.{u} ⟶ moduleFamily q (nullShape ⋙ linear.{u}) :=
  CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})) ≫ algebraFamily q

omit [SymmetricMonoidal q] in
@[reassoc]
lemma base_π : base A ≫ moduleFamily.π q _ = 𝟙 _ := by
  rw [Category.assoc, algebraFamily_π, lift_snd]

omit [SymmetricMonoidal q] in
lemma moduleShape_base (n : (nerve FinPointed.{u}) _⦋0⦌) : (moduleShape linear.{u}).app _
    (modVertex, (moduleFamily.π q (nullShape ⋙ linear.{u})).app _ ((base A).app _ n)) = n :=
  (moduleShape_app_modVertex _).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (base_π A) (op ⦋0⦌)) n)

/-- **Free modules are compatible with tensor products.** For every family `s` of objects over `⟨n⟩`
there is a family of modules over `⟨n⟩` such that the free modules on the pushforwards of `s` are
its pushforwards. -/
theorem exists_free (c : UnitalCleavage q) {n : FinPointed.{u}} (s : W ⟶ X)
    (hs : s ≫ q = const n.vertex) : ∃ s' : W ⟶ modulesOver A, s' ≫ π A = const n.vertex ∧
      ∀ {m : FinPointed.{u}} (f : n ⟶ m) (g : W ⟶ (fiber q m.vertex : SSet)),
        IsCoCartesianPushforward q (nerve.edgeMk f) s g →
        ∀ F : (fiber q m.vertex : SSet) ⟶ fiber (toAlgebra q) ((base A).app _ m.vertex),
          EquivalentFunctors (evalFiber q _ (moduleShape_base A m.vertex) ≫ F) (freeFiber _ c) →
          ∀ g' : W ⟶ (fiber (π A) m.vertex : SSet),
            g' ≫ (fiber (π A) m.vertex).ι ≫ ι A ≫ modules.toFamily q =
              g ≫ F ≫ (fiber (toAlgebra q) _).ι →
            IsCoCartesianPushforward (π A) (nerve.edgeMk f) s' g' := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_restr_nullShape q
  let β := base A
  let P := restr q nullShape linear.{u}
  let ev (m : FinPointed.{u}) := evalFiber q (β.app _ m.vertex) (moduleShape_base A m.vertex)
  obtain ⟨l, -, hl⟩ := (isCategoricalEquivalence_evalFiber q
    (moduleShape_base A n.vertex)).exists_equivalentFunctors
  let s₁ : W ⟶ (fiber q n.vertex : SSet) := fiber.lift s q _ hs
  have hs₁ : s₁ ≫ (fiber q n.vertex).ι = s := fiber.lift_ι _ _ _ _
  let S : W ⟶ (fiber P (β.app _ n.vertex) : SSet) := s₁ ≫ l
  have hS : EquivalentFunctors (S ≫ ev n) s₁ :=
    .trans (.of_eq (Category.assoc _ _ _)) ((hl.comp_left s₁).trans (.of_eq (Category.comp_id _)))
  let T : W ⟶ moduleFamily q (𝟭 MarkedFinPointed.{u}) := S ≫ freeFiber _ c ≫ (fiber _ _).ι
  have w : T ≫ toAlgebra q = const n.vertex ≫ β := by
    have h := congrArg (S ≫ freeFiber _ c ≫ ·) (fiber.ι_comp (toAlgebra q) (β.app _ n.vertex))
    refine .trans ?_ (h.trans ?_)
    · exact (Category.assoc _ _ _).trans (congrArg (S ≫ ·) (Category.assoc _ _ _))
    · rw [comp_const, comp_const, const_comp]
  refine ⟨(isPullback A).lift T (const n.vertex) w, (isPullback A).lift_snd _ _ w,
    fun {m} f g hg F hF g' hg' ↦ ?_⟩
  let e := (nerve.edgeMk f).map β
  obtain ⟨t⟩ := CoCartesianFibration.exists_transport P e
  have ht := t.isCoCartesianPushforward S
  -- The pushforward of the module objects.
  have h₁ : EquivalentFunctors ((S ≫ t.functor) ≫ ev m) g := by
    refine IsCoCartesianPushforward.equivalentFunctors_of_source (p := q) (e := nerve.edgeMk f) hS
      ?_ (by rwa [hs₁])
    have := ht.map (p' := q) (e' := nerve.edgeMk f) (i := evalMod q)
      (j := moduleFamily.π q (nullShape ⋙ linear.{u})) (g' := (S ≫ t.functor) ≫ ev m) ?_
      (fun _ _ _ h ↦ isCoCartesian_map_evalMod q h) ?_ ?_
    · refine (congrArg (IsCoCartesianPushforward q _ · _) ?_).mp this
      exact (Category.assoc _ _ _).trans (.trans (congrArg (S ≫ ·) (evalFiber_ι q _ _).symm)
        (Category.assoc _ _ _).symm)
    · rw [evalMod_comp]
      exact ((markedFamily.restr_ι_assoc _ _ _ _).trans
        (congrArg _ (ihomFamily.restr_π _ _))).symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (base_π A) (op ⦋1⦌)) _
    · rw [Category.assoc, evalFiber_ι]
  -- The pushforward of the free modules.
  have h₂ := ht.map (p' := toAlgebra q) (e' := e) (i := (freeAdjunction c).left) (j := 𝟙 _)
    (g' := (S ≫ t.functor) ≫ freeFiber _ c)
    ((freeAdjunction c).left_comp.trans (Category.comp_id _).symm)
    (fun _ _ _ h ↦ (freeAdjunction c).isCoCartesian_map (isIso_zigzag_freeAdjunction c) h)
    rfl (by rw [Category.assoc, freeFiber_ι])
  have h₃ : EquivalentFunctors ((S ≫ t.functor) ≫ freeFiber _ c) (g ≫ F) :=
    (hF.symm.comp_left _).trans (.trans (.of_eq (Category.assoc _ _ _).symm) (h₁.comp_right F))
  refine .of_isPullback (isPullback A) ((isPullback A).lift_snd _ _ w) (e' := e) rfl
    (g' := g ≫ F) ?_ ?_
  · rw [hg', Category.assoc]
  · rw [(isPullback A).lift_fst]
    refine (congrArg (IsCoCartesianPushforward (toAlgebra q) e · _) ?_).mp
      (h₂.of_equivalentFunctors h₃)
    rw [Category.assoc, ← freeFiber_ι]

end modulesOver

end SSet
