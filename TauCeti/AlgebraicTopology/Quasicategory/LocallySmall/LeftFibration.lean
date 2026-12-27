/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallFiber
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Local smallness of left fibrations and of comma quasicategories

The source of a left fibration `p : E ⟶ A` over a locally small quasicategory is locally small as
soon as the fibres of `p` have small models (`SSet.IsLocallySmall.of_leftFibration`), and
similarly for right fibrations (`SSet.IsLocallySmall.of_rightFibration`). In particular the comma quasicategory `A ×_B B_{b/}` of a functor between locally small quasicategories
is locally small (`SSet.comma.isLocallySmall`).

For vertices `x` and `y` of `E`, the map `E_{x/} ⟶ A_{p x/}` is a trivial fibration, so the fibre
`W` of `E_{x/} ⟶ A` over `p y` is weakly equivalent to the left mapping space from `p x` to `p y`.
The left mapping space from `x` to `y` is the fibre over `y` of the Kan fibration from `W` to the
fibre of `p` over `p y`.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.4 and §5.4.1.
-/

public section

universe w u

open CategoryTheory Simplicial HomotopicalAlgebra TauCeti
open scoped SSet.modelCategoryQuillen

namespace SSet

variable {A B E : SSet.{u}}

/-- **The source of a left fibration with small fibres over a locally small quasicategory is locally
small.** -/
theorem IsLocallySmall.of_leftFibration (p : E ⟶ A) [LeftFibration p] [A.Quasicategory]
    [IsLocallySmall.{w} A] (h : ∀ a, HasSmallSpaceModel.{w} (fiber p a : SSet.{u})) :
    IsLocallySmall.{w} E := by
  have : E.Quasicategory := quasicategory_of_innerFibration p
  rw [← isLocallySmall_op_iff]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := E.opObjEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := E.opObjEquiv.symm.surjective y
  rw [← hasSmallSpaceModel_op_iff,
    ← hasSmallSpaceModel_iff_of_iso (leftMappingSpace.rightMappingSpaceOpIso y x),
    ← hasSmallSpaceModel_iff_of_iso (leftMappingSpace.cosliceFiberIso y x)]
  let u := coslice.π (yonedaEquiv.symm y)
  -- The fibre `W` is a left mapping space of `A` up to a trivial fibration.
  have hW : HasSmallSpaceModel.{w} (fiber (u ≫ p) (p.app _ x) : SSet.{u}) := by
    have hy : 𝟙 Δ[0] ≫ yonedaEquiv.symm y ≫ p = yonedaEquiv.symm (p.app _ y) := by
      rw [Category.id_comp, yonedaEquiv_symm_comp]
    let g := fiber.map (coslice.map (𝟙 Δ[0]) p hy) (coslice.map_π _ _ hy) (p.app _ x)
    have : IsWeakHomotopyEquivalence g := isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map _ _ _)
        (coslice.rlp_map_of_leftFibration p _ hy))
    have : KanComplex (fiber (u ≫ p) (p.app _ x) : SSet.{u}) := inferInstance
    refine HasSmallSpaceModel.of_isWeakHomotopyEquivalence g ?_
    rw [hasSmallSpaceModel_iff_of_iso (leftMappingSpace.cosliceFiberIso _ _)]
    exact IsLocallySmall.hasSmallSpaceModel_leftMappingSpace _ _
  let q : (fiber (u ≫ p) (p.app _ x) : SSet.{u}) ⟶ (fiber p (p.app _ x) : SSet.{u}) :=
    fiber.map u rfl _
  have : LeftFibration q := LeftFibration.of_isPullback (fiber.isPullback_map u rfl _)
  have : Fibration q := LeftFibration.fibration_of_kanComplex q
  have sq := fiber.isPullback_map_const u p rfl x
  rw [hasSmallSpaceModel_iff_of_iso
    ((fiber.isPullback q (fiber.basePoint p rfl)).isoIsPullback _ _ sq).symm]
  exact hW.fiber (h _) _

/-- **The source of a right fibration with small fibres over a locally small quasicategory is
locally small.** -/
theorem IsLocallySmall.of_rightFibration (p : E ⟶ A) [RightFibration p] [A.Quasicategory]
    [IsLocallySmall.{w} A] (h : ∀ a, HasSmallSpaceModel.{w} (fiber p a : SSet.{u})) :
    IsLocallySmall.{w} E := by
  have : E.Quasicategory := quasicategory_of_innerFibration p
  rw [← isLocallySmall_op_iff]
  refine .of_leftFibration (opFunctor.map p) fun a ↦ ?_
  obtain ⟨a, rfl⟩ := A.opObjEquiv.symm.surjective a
  rw [fiber_opFunctor_map, ← hasSmallSpaceModel_iff_of_iso (Subcomplex.opIso _),
    hasSmallSpaceModel_op_iff]
  exact h a

/-- The fibres of the projection `A ×_B B_{b/} ⟶ A` are left mapping spaces of `B`, so they have
small models when `B` is locally small. -/
theorem comma.hasSmallSpaceModel_fiber (i : A ⟶ B) (b : B _⦋0⦌) [B.Quasicategory]
    [IsLocallySmall.{w} B] (a : A _⦋0⦌) :
    HasSmallSpaceModel.{w} (fiber (π i b) a : SSet.{u}) := by
  rw [hasSmallSpaceModel_iff_of_iso (fiber.isoOfIsPullback (isPullback i b).flip a),
    ← yonedaEquiv_symm_zero, hasSmallSpaceModel_iff_of_iso (leftMappingSpace.cosliceFiberIso _ _)]
  exact IsLocallySmall.hasSmallSpaceModel_leftMappingSpace _ _

/-- The comma quasicategory `A ×_B B_{b/}` of a functor between locally small quasicategories is
locally small. -/
instance comma.isLocallySmall (i : A ⟶ B) (b : B _⦋0⦌) [A.Quasicategory] [B.Quasicategory]
    [IsLocallySmall.{w} A] [IsLocallySmall.{w} B] : IsLocallySmall.{w} (comma i b) :=
  .of_leftFibration (π i b) (hasSmallSpaceModel_fiber i b)

end SSet
