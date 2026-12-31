/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.ConservativeRightAdjoint
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfSection
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Tensor
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Presentable

/-!
# The free module functor of a presentably symmetric monoidal quasicategory

Let `A` be a commutative algebra of a presentably symmetric monoidal quasicategory `C^⊗`. The
functor `C ⟶ Mod_A(C)` underlying the symmetric monoidal functor `x ↦ A ⊗ x` is left adjoint to the
forgetful functor, which is conservative and preserves small colimits.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.hasConservativeRightAdjoint_freeFunctor`

## References

* J. Lurie, *Higher Algebra*, Corollaries 4.2.3.7 and 4.2.4.8.
-/

public section

universe w

open CategoryTheory Simplicial TauCeti SSet.InfinityOperad

namespace SSet

open QCat modulesOver moduleFamily

variable {κ : Cardinal.{w}} {X : SSet.{w + 1}} {q : X ⟶ nerve FinPointed.{w + 1}}

namespace modulesOver

private lemma fiberMap_forgetTensor (A : (commAlgebras q : SSet) _⦋0⦌) :
    fiber.map (forgetTensor A) (forgetTensor_comp A) _ = forget A := by
  refine (cancel_mono (fiber q _).ι).1 ?_
  rw [fiber.map_ι, forget_eq, Category.assoc, underlying_ι,
    fiberIso_hom_ι_assoc, modules.toFamily_forgetAction_evalMod, modules.ι_forget]

end modulesOver

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal₃
    [SymmetricMonoidal q] : CoCartesianFibration q :=
  SymmetricMonoidal.toCoCartesianFibration

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) innerFibration_of_symmetricMonoidal₃ [SymmetricMonoidal q] :
    InnerFibration q :=
  SymmetricMonoidal.toCoCartesianFibration.toInnerFibration

namespace modulesOver

/-- The free functor over a finite pointed set. -/
private lemma exists_adjunction_fiber [SymmetricMonoidal q] (A : (commAlgebras q : SSet) _⦋0⦌)
    (c : UnitalCleavage q) (n : (nerve FinPointed.{w + 1}) _⦋0⦌)
    [InnerFibration (π A)] [InnerFibration (bareπ A)] :
    Nonempty (Bicategory.Adjunction (B := QCat.{w + 1})
      (a := ⟨fiber (bareπ A) n, inferInstance⟩) (b := ⟨fiber (π A) n, inferInstance⟩)
        (ObjectProperty.homMk (fiber.map (freeTensorAdjunction A c).left
          (freeTensorAdjunction A c).left_comp n))
        (ObjectProperty.homMk (fiber.map (toBare A) (toBare_bareπ A) n))) := by
  have := quasicategory_of_innerFibration (π A)
  let a := (freeTensorAdjunction A c).baseChange (fiber.isPullback (bareπ A) n)
    (fiber.isPullback (π A) n)
  have ha := (freeTensorAdjunction A c).isIso_zigzag_baseChange (fiber.isPullback (bareπ A) n)
    (fiber.isPullback (π A) n) (isIso_zigzag_freeTensorAdjunction A c)
  have h₁ : a.left = fiber.map (freeTensorAdjunction A c).left
      (freeTensorAdjunction A c).left_comp n := by
    refine (cancel_mono (fiber (π A) n).ι).1 ?_
    rw [fiber.map_ι]
    exact (freeTensorAdjunction A c).baseChange_left_fst _ _
  have h₂ : a.right = fiber.map (toBare A) (toBare_bareπ A) n := by
    refine (cancel_mono (fiber (bareπ A) n).ι).1 ?_
    rw [fiber.map_ι, ← freeTensorAdjunction_right A c]
    exact (freeTensorAdjunction A c).baseChange_right_fst _ _
  exact ⟨h₁ ▸ h₂ ▸ a.adjunction ha⟩

end modulesOver

/-- **The free module functor has a conservative right adjoint which preserves small colimits.** -/
theorem IsCardinalPresentablyMonoidal.hasConservativeRightAdjoint_freeFunctor
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) [SymmetricMonoidal q]
    (A : (commAlgebras q : SSet) _⦋0⦌) [InnerFibration (π A)] (hr : HasFiberwiseRealizations q)
    (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X) :
    HasConservativeRightAdjoint.{w}
      (C := ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩)
      (D := ⟨fiber (π A) (FinPointed.mk 1).vertex, inferInstance⟩)
      (ObjectProperty.homMk ((freeFunctor A hr c hs).fiberMap (FinPointed.mk 1).vertex)) := by
  let n := (FinPointed.mk.{w + 1} 1).vertex
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have := hb.toInnerFibration
  let C : QCat.{w + 1} := ⟨fiber q n, inferInstance⟩
  let B : QCat.{w + 1} := ⟨fiber (bareπ A) n, inferInstance⟩
  let D : QCat.{w + 1} := ⟨fiber (π A) n, inferInstance⟩
  have : HasColimitsOfSize.{w, w + 1} C.obj := hq.hasColimitsOfSize
  obtain ⟨F, ⟨adj⟩, hB, -, hF⟩ := modulesOver.exists_adjunction_forget.{w + 1} A hr
  have hF' : PreservesColimitsOfSize.{w, w + 1}
      (F.hom ≫ (ObjectProperty.homMk (forget A) : D ⟶ C).hom) :=
    (preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1 (hF hq.preservesTensorColimits)
  have hG : PreservesColimitsOfSize.{w, w + 1} (forget A) :=
    adj.preservesColimitsOfSize_of_isBarrBeck hB
  obtain ⟨adj'⟩ := exists_adjunction_fiber A c n
  let e : B ⟶ C := ObjectProperty.homMk (fiber.map (bareEval A) (bareEval_comp A) n)
  have he : IsCategoricalEquivalence e := .of_rlp_monomorphisms
    (MorphismProperty.of_isPullback (fiber.isPullback_map (bareEval A) (bareEval_comp A) n)
      (rlp_bareEval A))
  have hs' : s ≫ bareπ A = q := by rw [← bareEval_comp, reassoc_of% hs]
  let s' : C ⟶ B := ObjectProperty.homMk (fiber.map s hs' n)
  have h₁ : s' ≫ e = 𝟙 C := by
    refine ObjectProperty.hom_ext _ ((cancel_mono (fiber q n).ι).1 ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fiber.map_ι _ _ _)).trans ?_)
    refine (fiber.map_ι_assoc _ _ _ _).trans ((congrArg (_ ≫ ·) hs).trans ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ : fiber.map (toBare A) (toBare_bareπ A) n ≫ e.hom = forget A := by
    rw [← fiberMap_forgetTensor]
    refine (cancel_mono (fiber q n).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fiber.map_ι _ _ _)).trans ?_)
    refine (fiber.map_ι_assoc _ _ _ _).trans (.trans ?_ (fiber.map_ι _ _ _).symm)
    rw [forgetTensor_def]
  have h₃ : HasConservativeRightAdjoint.{w} (C := B) (D := D) (ObjectProperty.homMk
      (fiber.map (freeTensorAdjunction A c).left (freeTensorAdjunction A c).left_comp n)) := by
    refine ⟨_, ⟨adj'⟩, fun x y f hf ↦ hB.isEquivalence_of_map f ?_, ?_⟩
    · exact (hf.map e.hom).of_edge_eq (congrArg (fun k ↦ k.app _ f.edge) h₂)
    · refine (preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1 ?_
      refine .of_comp_right (Y := B) (Z := C) he ?_
      exact (congrArg (PreservesColimitsOfShapes _) h₂).mpr
        ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).2 hG)
  refine (congrArg (HasConservativeRightAdjoint.{w} (C := C) (D := D))
    (ObjectProperty.hom_ext _ ?_)).mp (h₃.comp_left (p := s') (.of_comp_right he (h₁ ▸ .id _)))
  refine (cancel_mono (fiber (π A) n).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fiber.map_ι _ _ _)).trans ?_)
  exact (fiber.map_ι_assoc _ _ _ _).trans (fiber.map_ι _ _ _).symm

end SSet

end
