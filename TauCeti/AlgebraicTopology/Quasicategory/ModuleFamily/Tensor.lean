/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeMonoidal
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonadicTensor

/-!
# The relative tensor product preserves colimits in each variable

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C` whose tensor product
preserves realizations in each variable. We study the underlying quasicategory `Mod_A(C)` of the
symmetric monoidal quasicategory `Mod_A(C)^⊗`: the functor to `C` which sends a module to its
underlying object has a left adjoint, which commutes with tensor products and satisfies the
Barr–Beck condition. It follows that the relative tensor product `⊗_A` preserves in each variable
all colimits which the tensor product of `C` preserves in each variable.

## Main definitions

* `SSet.modulesOver.fiberIso A n`: the fibres of `Mod_A(C)^⊗` are the fibres of the family of all
  modules.
* `SSet.modulesOver.forget A`: the underlying object of a module.

## Main results

* `SSet.modulesOver.hasFiberwiseRealizations_π`: `Mod_A(C)^⊗` has fibrewise realizations.
* `SSet.modulesOver.exists_adjunction_forget`: free modules.
* `SSet.modulesOver.preservesTensorColimits`: the relative tensor product preserves colimits.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.5.2.1 and Corollary 4.2.3.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w' u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad SSet.QCat

namespace SSet.modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]
  (A : (commAlgebras q : SSet) _⦋0⦌)

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) innerFibration : InnerFibration q :=
  SymmetricMonoidal.toCoCartesianFibration.toInnerFibration

omit [SymmetricMonoidal q] in
/-- The fibres of `Mod_A(C)^⊗` are the fibres of the family of all modules. -/
noncomputable def fiberIso (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (fiber (π A) n : SSet) ≅ fiber (toAlgebra q) ((base A).app _ n) :=
  fiber.isoOfIsPullback (isPullback A) n

omit [SymmetricMonoidal q] in
@[reassoc]
lemma fiberIso_hom_ι (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (fiberIso A n).hom ≫ (fiber (toAlgebra q) ((base A).app _ n)).ι =
      (fiber (π A) n).ι ≫ ι A ≫ modules.toFamily q :=
  fiber.isoOfIsPullback_hom_ι _ _

omit [SymmetricMonoidal q] in
@[reassoc]
lemma fiberIso_inv_ι (n : (nerve FinPointed.{u}) _⦋0⦌) :
    (fiberIso A n).inv ≫ (fiber (π A) n).ι ≫ ι A ≫ modules.toFamily q =
      (fiber (toAlgebra q) ((base A).app _ n)).ι := by
  rw [← fiberIso_hom_ι, Iso.inv_hom_id_assoc]

/-- The object of `C` underlying a module. -/
noncomputable def forget :
    (fiber (π A) (FinPointed.mk 1).vertex : SSet) ⟶ fiber q (FinPointed.mk 1).vertex :=
  (fiberIso A _).hom ≫ underlying q _ (moduleShape_base A _)

omit [SymmetricMonoidal q] in
lemma forget_eq : forget A = (fiberIso A _).hom ≫ underlying q _ (moduleShape_base A _) := (rfl)

/-- `Mod_A(C)^⊗` has fibrewise realizations. -/
theorem hasFiberwiseRealizations_π (hq : HasFiberwiseRealizations q) :
    HasFiberwiseRealizations (π A) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  exact .of_isPullback (isPullback A) (markedFamily.hasFiberwiseColimits_restr hq _ _ _)

/-- Realizations in the fibres of `Mod_A(C)^⊗` are computed pointwise. -/
theorem isColimitCocone_comp_evalAt (hq : HasFiberwiseRealizations q)
    {n : (nerve FinPointed.{u}) _⦋0⦌}
    {φ : join simplicialShape.{u} Δ[0] ⟶ modulesOver A} (hn : φ ≫ π A = const n)
    (hφ : IsColimitCocone φ) (k : (nerve MarkedFinPointed.{u}) _⦋0⦌) :
    IsColimitCocone (φ ≫ (ι A ≫ modules.toFamily q) ≫ markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q _ k) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_π A hq
  have hr : HasFiberwiseRealizations (toAlgebra q) :=
    markedFamily.hasFiberwiseColimits_restr hq _ _ _
  let D : QCat.{u} := ⟨fiber (π A) n, inferInstance⟩
  let j : D ⟶ fiberModules q ((base A).app _ n) := ObjectProperty.homMk (fiberIso A n).hom
  have hj : IsIso j := ⟨ObjectProperty.homMk (fiberIso A n).inv,
    ObjectProperty.hom_ext _ (fiberIso A n).hom_inv_id,
    ObjectProperty.hom_ext _ (fiberIso A n).inv_hom_id⟩
  let ψ : join simplicialShape.{u} Δ[0] ⟶ (fiber (π A) n : SSet) := fiber.lift φ (π A) n hn
  have hψι : ψ ≫ (fiber (π A) n).ι = φ := fiber.lift_ι _ _ _ _
  have hψ : IsColimitCocone ψ := isColimitCocone_of_comp_fiber_ι (hψι ▸ hφ)
  have h₁ : IsColimitCocone (ψ ≫ (fiberIso A n).hom) :=
    (IsCategoricalEquivalence.of_isIso j).preservesColimitsOfShapes
      (fun _ : Unit ↦ simplicialShape.{u}) () ψ hψ
  have h₂ := hr.isColimitCocone_comp_fiber_ι h₁
  have hw : (ψ ≫ (fiberIso A n).hom) ≫ (fiber (toAlgebra q) ((base A).app _ n)).ι =
      φ ≫ ι A ≫ modules.toFamily q := by
    rw [Category.assoc, fiberIso_hom_ι, reassoc_of% hψι]
  rw [hw] at h₂
  have hn' : (φ ≫ ι A ≫ modules.toFamily q) ≫ moduleFamily.π q _ = const n := by
    have hπ : toAlgebra q ≫ moduleFamily.π q (nullShape ⋙ linear.{u}) = moduleFamily.π q _ :=
      (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))
    rw [← hw, ← hπ, Category.assoc, fiber.ι_comp_assoc, const_comp, comp_const]
    exact congrArg const (ConcreteCategory.congr_hom (NatTrans.congr_app (base_π A) (op ⦋0⦌)) n)
  refine (congrArg IsColimitCocone (Category.assoc _ _ _)).mp
    (markedFamily.isColimitCocone_comp_evalAt hq h₂ (z := n) ?_ k)
  exact (congrArg (join.inl _ _ ≫ ·) hn').trans (comp_const _ _)

/-- The underlying object of a module preserves realizations. -/
theorem isColimitCocone_comp_forget (hq : HasFiberwiseRealizations q)
    {ψ : join simplicialShape.{u} Δ[0] ⟶ (fiber (π A) (FinPointed.mk 1).vertex : SSet)}
    (hψ : IsColimitCocone ψ) : IsColimitCocone (ψ ≫ forget A) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_π A hq
  let n : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
  refine isColimitCocone_of_comp_fiber_ι ?_
  have h := isColimitCocone_comp_evalAt A hq (n := n) (φ := ψ ≫ (fiber (π A) n).ι)
    (by rw [Category.assoc, fiber.ι_comp, comp_const])
    ((hasFiberwiseRealizations_π A hq).isColimitCocone_comp_fiber_ι hψ)
    ((nerveMap linear.{u}).app _ (nerveEquiv.symm (.mk 0, .up false)))
  refine (congrArg IsColimitCocone ?_).mp h
  rw [forget, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  refine (congrArg (fun k ↦ ψ ≫ (fiber (π A) n).ι ≫ ι A ≫ modules.toFamily q ≫ k)
    (forgetAction_evalAt _).symm).trans ?_
  refine (congrArg (ψ ≫ ·) (fiberIso_hom_ι_assoc A n _)).symm.trans ?_
  exact congrArg (fun k ↦ ψ ≫ (fiberIso A n).hom ≫ k)
    (underlying_ι q _ (moduleShape_base A n)).symm

/-- **Free modules.** The functor which sends a module to its underlying object satisfies the
Barr–Beck condition. It has a left adjoint, which commutes with tensor products; and if the tensor
product of `C` preserves the colimits of the shapes `K` in each variable, then so does the
functor which sends an object to the underlying object of the free module. -/
theorem exists_adjunction_forget (hq : HasFiberwiseRealizations q)
    [Quasicategory (fiber (π A) (FinPointed.mk 1).vertex : SSet)] :
    ∃ (F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{u}) ⟶
      ⟨fiber (π A) (FinPointed.mk 1).vertex, inferInstance⟩),
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (forget A))) ∧
      IsBarrBeck (forget A) ∧
      (∀ {W : SSet.{u}} {n : FinPointed.{u}} (s : W ⟶ X), s ≫ q = const n.vertex →
        ∃ s' : W ⟶ modulesOver A, s' ≫ π A = const n.vertex ∧
          ∀ (f : n ⟶ .mk 1) (g : W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)),
            IsCoCartesianPushforward q (nerve.edgeMk f) s g →
              IsCoCartesianPushforward (π A) (nerve.edgeMk f) s' (g ≫ F.hom)) ∧
      ∀ {ι : Type w'} {K : ι → SSet.{u}}, PreservesTensorColimits K q →
        PreservesColimitsOfShapes K (F.hom ≫ forget A) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_π A hq
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  let n : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
  let D : QCat.{u} := ⟨fiber (π A) n, inferInstance⟩
  let i := fiberIso A n
  let j : D ⟶ fiberModules q ((base A).app _ n) := ObjectProperty.homMk i.hom
  have hj : IsIso j := ⟨ObjectProperty.homMk i.inv, ObjectProperty.hom_ext _ i.hom_inv_id,
    ObjectProperty.hom_ext _ i.inv_hom_id⟩
  obtain ⟨F, ⟨adj⟩, hF⟩ := exists_adjunction_underlying _ (moduleShape_base A n) c
  obtain ⟨L, ⟨aL⟩, hL⟩ := exists_adjoint_inverse (IsCategoricalEquivalence.of_isIso j)
  have hL₁ : EquivalentFunctors i.inv L.hom := by
    have h := hL.comp_left i.inv
    rw [Category.comp_id] at h
    refine h.symm.trans (.of_eq ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.hom) i.inv_hom_id).trans
      (Category.id_comp _))
  have hL₂ : EquivalentFunctors (L.hom ≫ i.hom) (𝟙 _) :=
    (hL₁.symm.comp_right i.hom).trans (.of_eq i.inv_hom_id)
  have hB : IsBarrBeck (j.hom ≫ underlying q _ (moduleShape_base A n)) :=
    IsBarrBeck.comp_of_isCategoricalEquivalence (E := fiberModules q ((base A).app _ n))
      (C := ⟨fiber q n, inferInstance⟩) (isBarrBeck_underlying _ (moduleShape_base A n) hq)
      (.of_isIso j)
  refine ⟨F ≫ L, ⟨adj.comp aL⟩, hB, fun {W n} s hs ↦ ?_, fun {ι K} hK ↦ ?_⟩
  · obtain ⟨s', hs', h⟩ := exists_free A c s hs
    refine ⟨s', hs', fun f g hg ↦ ?_⟩
    refine (h f g hg F.hom hF (g ≫ F.hom ≫ i.inv) ?_).of_equivalentFunctors
      ((hL₁.comp_left F.hom).comp_left g)
    rw [Category.assoc, Category.assoc, fiberIso_inv_ι]
  · have hA : (moduleFamily.π q (nullShape ⋙ linear.{u})).app _ ((base A).app _ n) =
        (FinPointed.mk 1).vertex :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (base_π A) (op ⦋0⦌)) n
    have h := preservesColimitsOfShapes_underlying hA hK c hF
    refine (EquivalentFunctors.preservesColimitsOfShapes_iff K ?_).2 h
    refine .trans (.of_eq ?_) (((hL₂.comp_right (underlying q _ (moduleShape_base A n))).comp_left
      F.hom).trans (.of_eq ?_))
    · exact (Category.assoc _ _ _).trans (congrArg (F.hom ≫ ·) (Category.assoc _ _ _).symm)
    · exact congrArg (F.hom ≫ ·) (Category.id_comp _)

/-- **The relative tensor product preserves colimits in each variable.** -/
theorem preservesTensorColimits (hq : HasFiberwiseRealizations q) {ι : Type w'}
    {K : ι → SSet.{u}} (hC : HasColimitsOfShapes K (fiber q (FinPointed.mk 1).vertex : SSet))
    (hK : PreservesTensorColimits K q) : PreservesTensorColimits K (π A) := by
  have := symmetricMonoidal A hq
  have : CoCartesianFibration (π A) := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨F, ⟨adj⟩, hB, hF, hT⟩ := exists_adjunction_forget A hq
  obtain ⟨t, ht⟩ := exists_isTensorFunctor q
  obtain ⟨t', ht'⟩ := exists_isTensorFunctor (π A)
  refine adj.preservesTensorColimits_of_isBarrBeck hB (hasFiberwiseRealizations_π A hq)
    (fun _ _ hψ ↦ isColimitCocone_comp_forget A hq hψ) ht ht' ?_ hC hK (hT hK)
  obtain ⟨s, h₀, h₁, h₂⟩ := ht
  obtain ⟨s', -, hs'⟩ := hF s h₀.comp_eq
  refine (ht'.equivalentFunctors (hs' _ _ h₀) (hs' _ _ h₁) (hs' _ _ h₂)).trans (.of_eq ?_)
  congr 1

end SSet.modulesOver
