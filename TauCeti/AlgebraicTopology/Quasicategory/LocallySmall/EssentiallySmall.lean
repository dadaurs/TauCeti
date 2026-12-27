/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex

/-!
# Right fibrations over essentially small quasicategories

The total space of a right fibration with small fibres over a locally small quasicategory with
essentially small homotopy category again has an essentially small homotopy category
(`SSet.essentiallySmall_of_rightFibration`). This applies to the comma quasicategories
`A ×_B B_{/b}`, whose fibres over `A` are mapping spaces of `B`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

open CategoryTheory Simplicial Opposite TauCeti

universe w u

namespace SSet

open HomotopyCategory

variable {A B E : SSet.{u}}

/-- The total space of a right fibration with small fibres over an essentially small quasicategory
is essentially small. -/
theorem essentiallySmall_of_rightFibration (p : E ⟶ A) [RightFibration p] [A.Quasicategory]
    [IsLocallySmall.{w} A] [EssentiallySmall.{w} A.HomotopyCategory]
    (h : ∀ a, HasSmallSpaceModel.{w} (fiber p a : SSet.{u})) :
    haveI : E.Quasicategory := quasicategory_of_innerFibration p
    EssentiallySmall.{w} E.HomotopyCategory := by
  have : E.Quasicategory := quasicategory_of_innerFibration p
  have := IsLocallySmall.of_rightFibration.{w} p h
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} E
  obtain ⟨S, _, hS⟩ := exists_small_representatives.{w} A
  let I := Σ s : S, π₀ (fiber p s.val : SSet.{u})
  have (s : S) : Small.{w} (π₀ (fiber p s.val : SSet.{u})) := (h s.val).small_π₀
  choose v hv using fun s : S ↦ π₀.mk_surjective (X := (fiber p s.val : SSet.{u}))
  refine (essentiallySmall_iff _).2 ⟨small_of_surjective
    (f := fun i : I ↦ toSkeleton (mk (v i.1 i.2).val)) fun X ↦ ?_, inferInstance⟩
  obtain ⟨X, rfl⟩ := Quotient.mk_surjective X
  induction X with | mk x => ?_
  obtain ⟨y, hy, e, he⟩ := hS (p.app _ x)
  -- Transport `x` to the fibre over the representative `y`.
  obtain ⟨g, hg⟩ := nonempty_iso_mk_iff.1 ⟨(nonempty_iso_mk_iff.2 ⟨e, he⟩).some.symm⟩
  obtain ⟨x', l, -, hl⟩ := CartesianFibration.exists_isCartesian_lift (p := p) g
  have hx' : p.app _ x' = y := by rw [← (l.map p).src_eq, hl, g.src_eq]
  have hle : l.IsEquivalence := by
    rw [← Edge.isEquivalence_map_iff_of_rightFibration p l, Edge.isEquivalence_iff_of_edge_eq hl]
    exact hg
  let s : S := ⟨y, hy⟩
  let z : (fiber p s.val : SSet.{u}) _⦋0⦌ := ⟨x', by simp [s, hx', SimplexCategory.const_eq_id]⟩
  obtain ⟨f⟩ := (π₀.mk_eq_mk_iff_nonempty_edge (v s (π₀.mk z)) z).1 (hv s _)
  refine ⟨⟨s, π₀.mk z⟩, toSkeleton_eq_toSkeleton_iff.2 ?_⟩
  exact ⟨(nonempty_iso_mk_iff.2 ⟨f.map (fiber p _).ι,
    (Edge.isEquivalence_of_kanComplex f).map _⟩).some ≪≫ (nonempty_iso_mk_iff.2 ⟨l, hle⟩).some⟩

/-- The fibres of the projection `A ×_B B_{/b} ⟶ A` are right mapping spaces of `B`, so they have
small models when `B` is locally small. -/
theorem leftComma.hasSmallSpaceModel_fiber (i : A ⟶ B) (b : B _⦋0⦌) [B.Quasicategory]
    [IsLocallySmall.{w} B] (a : A _⦋0⦌) :
    HasSmallSpaceModel.{w} (fiber (π i b) a : SSet.{u}) := by
  rw [hasSmallSpaceModel_iff_of_iso (fiber.isoOfIsPullback (isPullback i b).flip a),
    ← yonedaEquiv_symm_zero, hasSmallSpaceModel_iff_of_iso (rightMappingSpace.sliceFiberIso _ _)]
  exact IsLocallySmall.hasSmallSpaceModel _ _

/-- The comma quasicategory `A ×_B B_{/b}` is locally small if `A` and `B` are. -/
instance leftComma.isLocallySmall (i : A ⟶ B) (b : B _⦋0⦌) [A.Quasicategory] [B.Quasicategory]
    [IsLocallySmall.{w} A] [IsLocallySmall.{w} B] : IsLocallySmall.{w} (leftComma i b) :=
  have : RightFibration (π i b) := .of_isPullback (isPullback i b).flip
  .of_rightFibration (π i b) (hasSmallSpaceModel_fiber i b)

/-- The comma quasicategory `A ×_B B_{/b}` is essentially small if `A` is essentially small and `B`
is locally small. -/
instance leftComma.essentiallySmall (i : A ⟶ B) (b : B _⦋0⦌) [A.Quasicategory] [B.Quasicategory]
    [IsLocallySmall.{w} A] [IsLocallySmall.{w} B] [EssentiallySmall.{w} A.HomotopyCategory] :
    EssentiallySmall.{w} (leftComma i b).HomotopyCategory :=
  have : RightFibration (π i b) := .of_isPullback (isPullback i b).flip
  essentiallySmall_of_rightFibration (π i b) (hasSmallSpaceModel_fiber i b)

end SSet
