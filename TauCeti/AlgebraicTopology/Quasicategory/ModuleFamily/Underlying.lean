/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Free
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Linear
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Fibration
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckEquivalence

/-!
# The underlying object of a module over a fixed algebra

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with underlying quasicategory `C` and
fibrewise realizations, and let `A` be a vertex of the family of algebras. The functor which sends a
module over `A` to its underlying object has a left adjoint and satisfies the Barr–Beck condition.
So the modules over `A` are the algebras of a coherent monad on `C`.

## Main definitions

* `SSet.moduleFamily.underlying`: the underlying object of a module over a fixed algebra.
* `SSet.moduleFamily.freeFiber`: the free functor on the objects without action.

## Main results

* `SSet.moduleFamily.isBarrBeck_underlying`: the Barr–Beck condition.
* `SSet.moduleFamily.exists_adjunction_underlying`: the free functor is left adjoint to the
  underlying object.

## References

* J. Lurie, *Higher Algebra*, Corollaries 4.2.3.5 and 4.2.4.8.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory TauCeti MarkedFinPointed SSet.QCat

namespace SSet.moduleFamily

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})
  (A : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌)

/-- The functor which forgets the action, on the modules over a fixed algebra. -/
noncomputable def forgetActionFiber :
    (fiber (toAlgebra q) A : SSet) ⟶ fiber (restr q nullShape linear.{u}) A :=
  fiber.map (forgetAction q) (forgetAction_restr q) A

@[reassoc (attr := simp)]
lemma forgetActionFiber_ι : forgetActionFiber q A ≫ (fiber (restr q nullShape linear.{u}) A).ι =
    (fiber (toAlgebra q) A).ι ≫ forgetAction q :=
  fiber.map_ι _ _ _

variable {b : (nerve FinPointed.{u}) _⦋0⦌}
  (h : (moduleShape linear.{u}).app _ (modVertex, (π q (nullShape ⋙ linear.{u})).app _ A) = b)

/-- The underlying object of a module over a fixed algebra. -/
noncomputable def underlying : (fiber (toAlgebra q) A : SSet) ⟶ fiber q b :=
  forgetActionFiber q A ≫ evalFiber q A h

@[reassoc (attr := simp)]
lemma underlying_ι : underlying q A h ≫ (fiber q b).ι =
    (fiber (toAlgebra q) A).ι ≫ forgetAction q ≫ evalMod q := by
  rw [underlying, Category.assoc, evalFiber_ι, forgetActionFiber_ι_assoc]

variable [SymmetricMonoidal q]

/-- The quasicategory of the modules over a fixed algebra. -/
noncomputable abbrev fiberModules : QCat.{u} := ⟨(fiber (toAlgebra q) A : SSet), inferInstance⟩

/-- The quasicategory of the objects without action over a fixed algebra. -/
private noncomputable abbrev fiberLinear : QCat.{u} :=
  ⟨(fiber (restr q nullShape linear.{u}) A : SSet), inferInstance⟩

omit [SymmetricMonoidal q] in
private lemma quasicategory_pullback {Y Z : SSet.{u}} (p : Y ⟶ Z) [InnerFibration p] (a : Z _⦋0⦌) :
    (Limits.pullback p (const a : Δ[0] ⟶ Z)).Quasicategory := by
  have : InnerFibration (Limits.pullback.snd p (const a : Δ[0] ⟶ Z)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
  exact quasicategory_of_innerFibration (Limits.pullback.snd p (const a : Δ[0] ⟶ Z))

private noncomputable abbrev pullbackModules : QCat.{u} :=
  ⟨Limits.pullback (toAlgebra q) (const A), quasicategory_pullback _ _⟩

private noncomputable abbrev pullbackLinear : QCat.{u} :=
  ⟨Limits.pullback (restr q nullShape linear.{u}) (const A), quasicategory_pullback _ _⟩

private noncomputable def isoModules : fiberModules q A ≅ pullbackModules q A :=
  ObjectProperty.isoMk _ (fiber.isPullback (toAlgebra q) A).isoPullback

private noncomputable def isoLinear : fiberLinear q A ≅ pullbackLinear q A :=
  ObjectProperty.isoMk _ (fiber.isPullback (restr q nullShape linear.{u}) A).isoPullback

variable {q} (c : UnitalCleavage q)

/-- The free functor over a fixed algebra. -/
noncomputable def freeFiber :
    (fiber (restr q nullShape linear.{u}) A : SSet) ⟶ fiber (toAlgebra q) A :=
  fiber.map (freeAdjunction c).left (freeAdjunction c).left_comp A

@[reassoc (attr := simp)]
lemma freeFiber_ι : freeFiber A c ≫ (fiber (toAlgebra q) A).ι =
    (fiber (restr q nullShape linear.{u}) A).ι ≫ (freeAdjunction c).left :=
  fiber.map_ι _ _ _

private lemma isoLinear_hom_left : (isoLinear q A).hom.hom ≫
    ((freeAdjunction c).pullback (const A : Δ[0] ⟶ _)).left = freeFiber A c ≫
      (isoModules q A).hom.hom := by
  refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₁ : (isoLinear q A).hom.hom ≫ Limits.pullback.fst _ _ = (fiber _ A).ι :=
    IsPullback.isoPullback_hom_fst _
  have h₂ : (isoModules q A).hom.hom ≫ Limits.pullback.fst _ _ = (fiber _ A).ι :=
    IsPullback.isoPullback_hom_fst _
  rw [Category.assoc, RelativeAdjunction.pullback_left_fst, reassoc_of% h₁, Category.assoc, h₂]
  exact (fiber.map_ι _ _ _).symm

private lemma isoModules_hom_right : (isoModules q A).hom.hom ≫
    ((freeAdjunction c).pullback (const A : Δ[0] ⟶ _)).right = forgetActionFiber q A ≫
      (isoLinear q A).hom.hom := by
  refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₁ : (isoLinear q A).hom.hom ≫ Limits.pullback.fst _ _ = (fiber _ A).ι :=
    IsPullback.isoPullback_hom_fst _
  have h₂ : (isoModules q A).hom.hom ≫ Limits.pullback.fst _ _ = (fiber _ A).ι :=
    IsPullback.isoPullback_hom_fst _
  rw [Category.assoc, RelativeAdjunction.pullback_right_fst, reassoc_of% h₂, Category.assoc, h₁,
    freeAdjunction_right]
  exact (fiber.map_ι _ _ _).symm

/-- The equivalence between the pullback and the fibre of `q`. -/
private noncomputable abbrev evalPullback :
    pullbackLinear q A ⟶ (⟨(fiber q b : SSet), inferInstance⟩ : QCat.{u}) :=
  (isoLinear q A).inv ≫ ObjectProperty.homMk (evalFiber q A h)

private lemma isCategoricalEquivalence_evalPullback :
    IsCategoricalEquivalence (evalPullback A h) :=
  (IsCategoricalEquivalence.of_isIso (isoLinear q A).inv).comp
    (isCategoricalEquivalence_evalFiber q h)

private lemma underlying_eq : ((isoModules q A).hom.hom ≫
    ((freeAdjunction c).pullback (const A : Δ[0] ⟶ _)).right) ≫ (evalPullback A h).hom =
      underlying q A h := by
  rw [isoModules_hom_right]
  have h' : (isoLinear q A).hom.hom ≫ (isoLinear q A).inv.hom = 𝟙 _ :=
    congrArg (·.hom) (isoLinear q A).hom_inv_id
  change (_ ≫ _) ≫ (isoLinear q A).inv.hom ≫ evalFiber q A h = _
  rw [Category.assoc, reassoc_of% h']
  rfl

/-- **The underlying object of a module satisfies the Barr–Beck condition.** -/
theorem isBarrBeck_underlying (hq : HasFiberwiseRealizations q) :
    IsBarrBeck (underlying q A h) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  rw [← underlying_eq A h c]
  refine IsBarrBeck.comp_right_of_isCategoricalEquivalence ?_
    (isCategoricalEquivalence_evalPullback A h)
  refine IsBarrBeck.comp_of_isCategoricalEquivalence (C := pullbackLinear q A)
    (E := pullbackModules q A) (K := (isoModules q A).hom) ?_ (.of_isIso _)
  refine (freeAdjunction c).isBarrBeck_pullback
    (markedFamily.hasFiberwiseRealizations_restr hq _ _ _) ?_ ?_ A
  · rw [freeAdjunction_right]
    exact fun _ _ e he ↦ isEquivalence_of_map_forgetAction e he
  · rw [freeAdjunction_right]
    intro A ψ hA hψ
    refine isColimitCocone_comp_forgetAction hq (n := (π q _).app _ A) ?_ hψ
    rw [← const_comp, ← hA, Category.assoc]
    exact congrArg _ ((markedFamily.restr_ι_assoc _ _ _ _).trans
      (congrArg _ (ihomFamily.restr_π _ _))).symm

/-- A categorical equivalence has a left adjoint, which is an inverse. -/
lemma exists_adjoint_inverse {C D : QCat.{u}} {F : C ⟶ D} (hF : IsCategoricalEquivalence F) :
    ∃ G : D ⟶ C, Nonempty (Bicategory.Adjunction G F) ∧
      EquivalentFunctors (F.hom ≫ G.hom) (𝟙 _) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence F).1 hF
  exact ⟨e.inv, ⟨(Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm).adj⟩,
    (EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_iso e.unit)).symm⟩

/-- **Free modules over a fixed algebra.** The functor which sends a module over a fixed algebra to
its underlying object has a left adjoint. -/
theorem exists_adjunction_underlying :
    ∃ F : (⟨(fiber q b : SSet), inferInstance⟩ : QCat.{u}) ⟶ fiberModules q A,
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (underlying q A h))) ∧
        EquivalentFunctors (evalFiber q A h ≫ F.hom) (freeFiber A c) := by
  have := quasicategory_pullback (toAlgebra q) A
  have := quasicategory_pullback (restr q nullShape linear.{u}) A
  obtain ⟨L, ⟨aL⟩, hL⟩ := exists_adjoint_inverse (isCategoricalEquivalence_evalPullback A h)
  obtain ⟨M, ⟨aM⟩, hM⟩ := exists_adjoint_inverse
    (IsCategoricalEquivalence.of_isIso (isoModules q A).hom)
  let a := ((freeAdjunction c).pullback (const A : Δ[0] ⟶ _)).adjunction fun x ↦
    (freeAdjunction c).isIso_zigzag_pullback _ (isIso_zigzag_freeAdjunction c) x
  have hR : ((isoModules q A).hom ≫ ObjectProperty.homMk
      ((freeAdjunction c).pullback (const A : Δ[0] ⟶ _)).right) ≫ evalPullback A h =
        ObjectProperty.homMk (underlying q A h) :=
    ObjectProperty.hom_ext _ (underlying_eq A h c)
  refine ⟨_, ⟨hR ▸ aL.comp (a.comp aM)⟩, ?_⟩
  have hev : evalFiber q A h = (isoLinear q A).hom.hom ≫ (evalPullback A h).hom := by
    have h' : (isoLinear q A).hom.hom ≫ (isoLinear q A).inv.hom = 𝟙 _ :=
      congrArg (·.hom) (isoLinear q A).hom_inv_id
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ evalFiber q A h) h'.symm)).trans
      (Category.assoc _ _ _)
  have h₁ := (hL.comp_right (((freeAdjunction c).pullback (const A : Δ[0] ⟶ _)).left ≫
    M.hom)).comp_left (isoLinear q A).hom.hom
  have h₂ := hM.comp_left (freeFiber A c)
  rw [Category.id_comp, ← Category.assoc (isoLinear q A).hom.hom
    ((freeAdjunction c).pullback _).left, isoLinear_hom_left, Category.assoc] at h₁
  rw [hev]
  refine .trans (.of_eq ?_) ((h₁.trans h₂).trans (.of_eq (Category.comp_id _)))
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)

end SSet.moduleFamily
