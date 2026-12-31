/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
public import TauCeti.CategoryTheory.Bicategory.Tower.Transport

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Op
import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.MapCategory.PrecompEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.UniversalProperty

/-!
# Functors out of a small quasicategory as right adjoints

Let `A` be a small quasicategory. Functors from `A` to a locally small quasicategory `D` with small
colimits are the restrictions of left adjoint functors from the quasicategory of presheaves on `A`,
along the Yoneda embedding. Dually, let `E` be the opposite of the quasicategory of presheaves on
`A.op`. Functors from `A` to a locally small quasicategory `D` with small limits are the
restrictions of right adjoint functors `E ⟶ D`.

Thus a statement on right adjoint functors `E ⟶ D` for all locally small `E` with small colimits
implies a statement on all functors from small quasicategories to `D`.

## Main results

* `SSet.QCat.isRightAdjoint_iff_isLeftAdjoint_opMap`: right adjoints are the functors whose opposite
  is a left adjoint.
* `SSet.QCat.isPrecompEquivalence_yonedaEmbedding`: restriction of left adjoints along the Yoneda
  embedding.
* `SSet.QCat.exists_isPrecompEquivalence_isRightAdjoint`: functors on a small quasicategory are
  right adjoints on a locally small quasicategory with small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.1.5.6.
-/

public section

universe w u

open CategoryTheory Simplicial Bicategory

namespace SSet.QCat

/-- **Duality of adjoints.** A functor is a right adjoint exactly when its opposite is a left
adjoint. -/
lemma isRightAdjoint_iff_isLeftAdjoint_opMap {C D : QCat.{u}} (F : C ⟶ D) :
    IsRightAdjoint F ↔ IsLeftAdjoint (opMap F) := by
  refine ⟨fun ⟨⟨_, a⟩⟩ ↦ (nonempty_adjunction_op a).elim .mk, fun ⟨⟨_, a⟩⟩ ↦ ?_⟩
  obtain ⟨a⟩ := nonempty_adjunction_op a
  let eC := equivalenceOfIso (C := C.opposite.opposite) (D := C)
    (opFunctorCompOpFunctorIso.app C.obj)
  let eD := equivalenceOfIso (C := D.opposite.opposite) (D := D)
    (opFunctorCompOpFunctorIso.app D.obj)
  have hF : (eC.inv ≫ opMap (opMap F)) ≫ eD.hom = F := by
    rw [equivalenceOfIso_inv, equivalenceOfIso_hom]
    ext1
    exact (Iso.inv_comp_eq (opFunctorCompOpFunctorIso.app C.obj)).2
      (opFunctorCompOpFunctorIso.hom.naturality F.hom)
  obtain ⟨b⟩ : Nonempty (Bicategory.Adjunction eD.inv eD.hom) := ⟨eD.symm.adj⟩
  exact .mk (hF ▸ b.comp (a.comp eC.adj))

/-- **Restriction along the Yoneda embedding.** Let `A` be a small quasicategory and `D` a locally
small quasicategory with small colimits. Then restriction along the Yoneda embedding is an
equivalence from left adjoint functors on presheaves to functors `A ⟶ D`. -/
theorem isPrecompEquivalence_yonedaEmbedding (A : QCat.{w + 1})
    [Small.{w} (Σ n : ℕ, A.obj _⦋n⦌)] (D : QCat.{w + 1}) [IsLocallySmall.{w} D.obj]
    [HasColimitsOfSize.{w, w + 1} D.obj] :
    IsPrecompEquivalence (M := D) (X := A) (Y := ⟨presheaves.{w} A.obj, inferInstance⟩)
      (ObjectProperty.homMk (yonedaEmbedding A.obj)) (fun f ↦ IsLeftAdjoint f) fun _ ↦ True := by
  have h := yonedaEmbedding.isUniversal A.obj
    (Q := fun D ↦ HasColimitsOfSize.{w, w + 1} D.obj) fun _ h ↦ h
  refine isPrecompEquivalence_of_isCategoricalEquivalence (ColimitSketch.restrictFunctors_ι _ _)
    (h.isCategoricalEquivalence D ‹_›) (fun f ↦ ?_) fun f ↦ ?_
  · refine .trans ?_ (iff_of_eq (congrArg (ColimitSketch.IsContinuous _)
      (Equiv.apply_symm_apply (ihomObj₀Equiv _ D.obj) f.hom).symm))
    exact (preservesSmallColimits_iff_isLeftAdjoint.{w, w + 1} f).symm.trans
      (preservesSmallColimits_iff.{w, w + 1} _ |>.trans
        (preservesColimitsOfShapes_smallShape_iff _).symm)
  · exact iff_of_true trivial fun _ _ h ↦ h.elim

/-- **Functors on a small quasicategory as right adjoints.** Let `A` be a small quasicategory. There
is a functor from `A` to a locally small quasicategory `E` with small limits and colimits along
which right adjoint functors `E ⟶ D` restrict to all functors `A ⟶ D`, for every locally small
quasicategory `D` with small limits. -/
theorem exists_isPrecompEquivalence_isRightAdjoint (A : QCat.{w + 1})
    [Small.{w} (Σ n : ℕ, A.obj _⦋n⦌)] : ∃ (E : QCat.{w + 1}) (y : A ⟶ E),
      IsLocallySmall.{w} E.obj ∧ HasLimitsOfSize.{w, w + 1} E.obj ∧
      HasColimitsOfSize.{w, w + 1} E.obj ∧
      ∀ (D : QCat.{w + 1}) [IsLocallySmall.{w} D.obj] [HasLimitsOfSize.{w, w + 1} D.obj],
        IsPrecompEquivalence (M := D) y (fun f ↦ IsRightAdjoint f) fun _ ↦ True := by
  have : Small.{w} (Σ n : ℕ, A.opposite.obj _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n, A.obj _⦋n⦌))
  let P : QCat.{w + 1} := ⟨presheaves.{w} A.opposite.obj, inferInstance⟩
  let e := (equivalenceOfIso (C := P.opposite.opposite) (D := P)
    (opFunctorCompOpFunctorIso.app P.obj)).symm
  obtain ⟨y, hy⟩ := opFunctor.map_surjective
    (yonedaEmbedding A.opposite.obj ≫ (opFunctorCompOpFunctorIso.app P.obj).inv)
  refine ⟨P.opposite, ObjectProperty.homMk y, inferInstance, inferInstance, inferInstance,
    fun D _ _ ↦ ?_⟩
  have h := (isPrecompEquivalence_yonedaEmbedding A.opposite D.opposite).trans
    (e.isPrecompEquivalence (M := D.opposite) (Q' := fun f ↦ IsLeftAdjoint f)
      (fun f ↦ ?_) ?_) fun _ _ ↦ trivial
  · have hy' : opMap (ObjectProperty.homMk y : A ⟶ P.opposite) =
        ObjectProperty.homMk (yonedaEmbedding A.opposite.obj) ≫ e.hom := by
      refine .trans ?_ (congrArg (_ ≫ ·) (equivalenceOfIso_inv _).symm)
      ext1
      exact hy
    have h := (congrArg (fun j ↦ IsPrecompEquivalence (M := D.opposite) j
      (fun f ↦ IsLeftAdjoint f) fun _ ↦ True) hy').mpr h
    exact (congrArg (fun q ↦ IsPrecompEquivalence _ q _) (funext fun f ↦ propext
      (isRightAdjoint_iff_isLeftAdjoint_opMap f))).mpr (isPrecompEquivalence_of_op h)
  · refine ⟨fun ⟨⟨_, a⟩⟩ ↦ .mk (e.adj.comp a), fun ⟨⟨_, a⟩⟩ ↦ ?_⟩
    exact (isLeftAdjoint_iff_of_iso ((Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso e.counit f ≪≫ Bicategory.leftUnitor f)).1 (.mk (e.symm.adj.comp a))
  · exact fun i ↦ (isLeftAdjoint_iff_of_iso i).1

end SSet.QCat

end
