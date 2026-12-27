/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.LeftComparison
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence

/-!
# Local smallness of the opposite quasicategory

The opposite of a Kan complex with a small model has a small model
(`TauCeti.hasSmallSpaceModel_op_iff`). The right mapping spaces of `Xᵒᵖ` are the opposites of the
left mapping spaces of `X`, and these are weakly equivalent to the right mapping spaces of `X`.
Hence a quasicategory is locally small exactly when its opposite is (`SSet.isLocallySmall_op_iff`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and Corollary 4.2.1.8.
-/

public section

universe w u

open CategoryTheory SSet Simplicial

namespace TauCeti

private lemma hasSmallSpaceModel_op {X : SSet.{u}} [KanComplex X]
    (h : HasSmallSpaceModel.{w} X) : HasSmallSpaceModel.{w} X.op := by
  obtain ⟨M⟩ := (hasSmallSpaceModel_iff_nonempty _).1 h
  have hX : KanComplex (uliftFunctor.{w}.obj X).op := (kanComplex_op_iff _).2 inferInstance
  have hM : KanComplex (uliftFunctor.{u}.obj M.model).op := (kanComplex_op_iff _).2 inferInstance
  obtain ⟨H⟩ := M.homotopyHomInvId.op.nonempty_symm
  obtain ⟨J⟩ := M.homotopyInvHomId.op.nonempty_symm
  let a := opFunctorCompUliftFunctorIso.app M.model
  let b := opFunctorCompUliftFunctorIso.app X
  have h₁ : a.hom ≫ (opFunctor.map (M.hom ≫ M.inv)) ≫ a.inv =
      (a.hom ≫ opFunctor.map M.hom ≫ b.inv) ≫ b.hom ≫ opFunctor.map M.inv ≫ a.inv := by simp
  have h₂ : b.hom ≫ (opFunctor.map (M.inv ≫ M.hom)) ≫ b.inv =
      (b.hom ≫ opFunctor.map M.inv ≫ a.inv) ≫ a.hom ≫ opFunctor.map M.hom ≫ b.inv := by simp
  have h₃ : a.hom ≫ opFunctor.map (𝟙 _) ≫ a.inv = 𝟙 _ := by simp
  have h₄ : b.hom ≫ opFunctor.map (𝟙 _) ≫ b.inv = 𝟙 _ := by simp
  exact (hasSmallSpaceModel_iff_nonempty _).2 ⟨{
    model := M.model.op
    kanComplex := (kanComplex_op_iff _).2 inferInstance
    hom := a.hom ≫ opFunctor.map M.hom ≫ b.inv
    inv := b.hom ≫ opFunctor.map M.inv ≫ a.inv
    homotopyHomInvId := h₁ ▸ h₃ ▸ (H.postcomp a.inv).precomp a.hom
    homotopyInvHomId := h₂ ▸ h₄ ▸ (J.postcomp b.inv).precomp b.hom }⟩

/-- A Kan complex has a small model exactly when its opposite has one. -/
theorem hasSmallSpaceModel_op_iff (X : SSet.{u}) [KanComplex X] :
    HasSmallSpaceModel.{w} X.op ↔ HasSmallSpaceModel.{w} X := by
  refine ⟨fun h ↦ ?_, hasSmallSpaceModel_op⟩
  have : KanComplex X.op := (kanComplex_op_iff _).2 inferInstance
  exact (hasSmallSpaceModel_iff_of_iso (opFunctorCompOpFunctorIso.app X)).1
    (hasSmallSpaceModel_op h)

end TauCeti

namespace SSet

open TauCeti

variable {X : SSet.{u}} [X.Quasicategory]

/-- The left mapping spaces of a locally small quasicategory have small models. -/
theorem IsLocallySmall.hasSmallSpaceModel_leftMappingSpace [IsLocallySmall.{w} X]
    (x y : X _⦋0⦌) : HasSmallSpaceModel.{w} (X.leftMappingSpace x y : SSet.{u}) := by
  rw [hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (leftMappingSpace.toMappingSpace x y),
    ← hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (rightMappingSpace.toMappingSpace x y)]
  exact IsLocallySmall.hasSmallSpaceModel x y

/-- The opposite of a locally small quasicategory is locally small. -/
instance isLocallySmall_op [IsLocallySmall.{w} X] : IsLocallySmall.{w} X.op where
  hasSmallSpaceModel x y := by
    obtain ⟨x, rfl⟩ := X.opObjEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := X.opObjEquiv.symm.surjective y
    rw [← hasSmallSpaceModel_op_iff,
      ← hasSmallSpaceModel_iff_of_iso (leftMappingSpace.rightMappingSpaceOpIso y x)]
    exact IsLocallySmall.hasSmallSpaceModel_leftMappingSpace y x

/-- A quasicategory is locally small exactly when its opposite is. -/
theorem isLocallySmall_op_iff : IsLocallySmall.{w} X.op ↔ IsLocallySmall.{w} X :=
  ⟨fun _ ↦ (isLocallySmall_iff_of_iso (opFunctorCompOpFunctorIso.app X)).1
    (isLocallySmall_op (X := X.op)), fun _ ↦ inferInstance⟩

end SSet
