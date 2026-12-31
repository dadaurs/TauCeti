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
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CocompletionULift
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpaceULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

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
* `SSet.QCat.exists_isPrecompEquivalence_isLeftAdjoint`: functors on a small quasicategory are
  left adjoints on presheaves.
* `SSet.QCat.exists_isPrecompEquivalence_isRightAdjoint`: functors on a small quasicategory are
  right adjoints on a locally small quasicategory with small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.1.5.6.
-/

public section

universe w v u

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

/-- **Functors on a small quasicategory as left adjoints.** Let `A` be a small quasicategory. There
is a functor from `A` to a presentable quasicategory `P`, the Yoneda embedding, along which left
adjoint functors `P ⟶ D` restrict to all functors `A ⟶ D`, for every locally small quasicategory `D`
with small colimits. -/
theorem exists_isPrecompEquivalence_isLeftAdjoint (A : QCat.{max (w + 1) v})
    [Small.{w} (Σ n : ℕ, A.obj _⦋n⦌)] : ∃ (P : QCat.{max (w + 1) v}) (y : A ⟶ P),
      IsPresentable.{w, max (w + 1) v} P.obj ∧
      ∀ (D : QCat.{max (w + 1) v}) [IsLocallySmall.{w} D.obj]
        [HasColimitsOfSize.{w, max (w + 1) v} D.obj],
        IsPrecompEquivalence (M := D) y (fun f ↦ IsLeftAdjoint f) fun _ ↦ True := by
  obtain ⟨A₀, _, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj_of_small.{w, v, w + 1} A.obj
  have : Quasicategory (uliftFunctor.{v}.obj A₀) := quasicategory_of_iso e
  have : Quasicategory A₀ := (quasicategory_uliftFunctor_obj_iff A₀).1 inferInstance
  let P : QCat.{max (w + 1) v} := ⟨uliftFunctor.{v}.obj (presheaves.{w} A₀), inferInstance⟩
  have hP : IsPresentable.{w, max (w + 1) v} P.obj := by
    have := presheaves.isCardinalAccessible (A := A₀) Cardinal.isRegular_aleph0
    have h₁ : IsCardinalAccessible P.obj Cardinal.aleph0.{w} :=
      isCardinalAccessible_uliftFunctor_obj.{w, v, w + 1}
    have : IsAccessible.{w} P.obj := ⟨⟨_, h₁⟩⟩
    have : HasColimitsOfSize.{w, max (w + 1) v} P.obj :=
      hasColimitsOfSize_uliftFunctor_obj.{w, v, w + 1}
    constructor
  let y : A ⟶ P := ObjectProperty.homMk (e.inv ≫ uliftFunctor.{v}.map (yonedaEmbedding A₀))
  refine ⟨P, y, hP, fun D _ _ ↦ ?_⟩
  have h := IsCompletelyCompactGenerating.isUniversal.{w, max (w + 1) v} y (fun a b ↦ ?_) ?_
    (Q := fun D ↦ HasColimitsOfSize.{w, max (w + 1) v} D.obj) fun _ h ↦ h
  · refine isPrecompEquivalence_of_isCategoricalEquivalence (ColimitSketch.restrictFunctors_ι _ _)
      (h.isCategoricalEquivalence D ‹_›) (fun f ↦ ?_) fun f ↦ ?_
    · refine .trans ?_ (iff_of_eq (congrArg (ColimitSketch.IsContinuous _)
        (Equiv.apply_symm_apply (ihomObj₀Equiv _ D.obj) f.hom).symm))
      exact (preservesSmallColimits_iff_isLeftAdjoint.{w, max (w + 1) v} f).symm.trans
        (preservesSmallColimits_iff.{w, max (w + 1) v} _ |>.trans
          (preservesColimitsOfShapes_smallShape_iff _).symm)
    · exact iff_of_true trivial fun _ _ h ↦ h.elim
  · change IsWeakHomotopyEquivalence (rightMappingSpace.map a b (e.inv ≫ _))
    have h₂ := (rightMappingSpace.isWeakHomotopyEquivalence_map_uliftFunctor_map_iff.{v, w + 1}
      (yonedaEmbedding A₀) (e.inv.app _ a).down (e.inv.app _ b).down).2
        (yonedaEmbedding.isWeakHomotopyEquivalence_map _ _)
    let i : A ⟶ ⟨uliftFunctor.{v}.obj A₀, ‹_›⟩ := ObjectProperty.homMk e.inv
    have : IsIso i := ⟨ObjectProperty.homMk e.hom, ObjectProperty.hom_ext _ e.inv_hom_id,
      ObjectProperty.hom_ext _ e.hom_inv_id⟩
    have h₁ : IsWeakHomotopyEquivalence (rightMappingSpace.map a b e.inv) :=
      ((isCategoricalEquivalence_iff i).1 (.of_isIso i)).1 a b
    rw [rightMappingSpace.map_comp]
    exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _ h₁ h₂
  · have h := (yonedaEmbedding.isCompletelyCompactGenerating A₀).uliftFunctor_obj.{v, w, w + 1}
    refine (congrArg _ (funext fun x ↦ propext ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩)).mp h
    · refine ⟨e.hom.app _ (A₀.uliftFunctorObjEquiv _ a), ?_⟩
      refine (congrArg ((uliftFunctor.{v}.map (yonedaEmbedding A₀)).app _)
        (congrArg (fun f ↦ f.app _ (A₀.uliftFunctorObjEquiv _ a)) e.hom_inv_id)).trans ?_
      refine (uliftFunctor_map_uliftFunctorObjEquiv ..).trans ?_
      rw [ha, Equiv.apply_symm_apply]
    · obtain ⟨b, hb⟩ := (A₀.uliftFunctorObjEquiv.{v} _).surjective (e.inv.app _ a)
      refine ⟨b, (Equiv.eq_symm_apply _).2 (.trans ?_ ha)⟩
      refine (uliftFunctor_map_uliftFunctorObjEquiv ..).symm.trans ?_
      exact congrArg ((uliftFunctor.{v}.map (yonedaEmbedding A₀)).app _) hb

/-- **Functors on a small quasicategory as right adjoints.** Let `A` be a small quasicategory. There
is a functor from `A` to a locally small quasicategory `E` with small limits and colimits along
which right adjoint functors `E ⟶ D` restrict to all functors `A ⟶ D`, for every locally small
quasicategory `D` with small limits. -/
theorem exists_isPrecompEquivalence_isRightAdjoint (A : QCat.{max (w + 1) v})
    [Small.{w} (Σ n : ℕ, A.obj _⦋n⦌)] : ∃ (E : QCat.{max (w + 1) v}) (y : A ⟶ E),
      IsLocallySmall.{w} E.obj ∧ HasLimitsOfSize.{w, max (w + 1) v} E.obj ∧
      HasColimitsOfSize.{w, max (w + 1) v} E.obj ∧
      ∀ (D : QCat.{max (w + 1) v}) [IsLocallySmall.{w} D.obj]
        [HasLimitsOfSize.{w, max (w + 1) v} D.obj],
        IsPrecompEquivalence (M := D) y (fun f ↦ IsRightAdjoint f) fun _ ↦ True := by
  have : Small.{w} (Σ n : ℕ, A.opposite.obj _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n, A.obj _⦋n⦌))
  obtain ⟨P, z, hP, hz⟩ := exists_isPrecompEquivalence_isLeftAdjoint.{w, v} A.opposite
  let e := (equivalenceOfIso (C := P.opposite.opposite) (D := P)
    (opFunctorCompOpFunctorIso.app P.obj)).symm
  obtain ⟨y, hy⟩ := opFunctor.map_surjective
    (z.hom ≫ (opFunctorCompOpFunctorIso.app P.obj).inv)
  have : IsLocallySmall.{w} P.obj := hP.toIsAccessible.isLocallySmall
  refine ⟨P.opposite, ObjectProperty.homMk y, inferInstance, inferInstance, inferInstance,
    fun D _ _ ↦ ?_⟩
  have h := (hz D.opposite).trans
    (e.isPrecompEquivalence (M := D.opposite) (Q' := fun f ↦ IsLeftAdjoint f)
      (fun f ↦ ?_) ?_) fun _ _ ↦ trivial
  · have hy' : opMap (ObjectProperty.homMk y : A ⟶ P.opposite) = z ≫ e.hom := by
      refine .trans ?_ (congrArg (_ ≫ ·) (equivalenceOfIso_inv _).symm)
      ext1
      exact hy
    have h := (congrArg (fun j ↦ IsPrecompEquivalence (M := D.opposite) j
      (fun f ↦ IsLeftAdjoint f) fun _ ↦ True) hy').mpr h
    exact (congrArg (fun q ↦ IsPrecompEquivalence _ q _) (funext fun f ↦ propext
      (isRightAdjoint_iff_isLeftAdjoint_opMap f))).mpr (isPrecompEquivalence_of_op h)
  · exact (e.isLeftAdjoint_comp_iff f).symm
  · exact fun i ↦ (isLeftAdjoint_iff_of_iso i).1

end SSet.QCat

end
