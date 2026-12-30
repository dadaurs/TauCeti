/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LastFiber
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic

/-!
# Limits in the fibres of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration and `K` a simplicial set with a terminal vertex. Every
limit of shape `K` in a fibre of `p` is a limit in `X`. Unlike for colimits, there is no condition
on the transport functors. The reason is that the inclusion of the fibre `X_s` into the pullback of
`p` to the slice `S_{/s}` has a left adjoint, so it preserves limits, and that the projection of
this pullback to `X` is a right fibration, so it preserves limits of shape `K`.

Limits are expressed by `SSet.IsLimitCone`.

## Main results

* `SSet.isColimitCocone_comp_iff_of_leftFibration`: left fibrations preserve and reflect colimits
  of shapes with a left anodyne vertex.
* `SSet.IsLimitCone.comp_fiber_ι`: limits in the fibres are limits.
* `SSet.isLimitCone_of_comp_fiber_ι`: the inclusions of the fibres of an inner fibration reflect
  limits of weakly contractible shapes.
* `SSet.hasFiberwiseLimits_of_fiber`: a coCartesian fibration whose fibres have limits has fibrewise
  limits.

## References

* J. Lurie, *Higher Topos Theory*, §4.3.1.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet

variable {K X Y S : SSet.{u}}

/-- A simplicial set with a vertex whose inclusion is left anodyne is weakly contractible. -/
lemma IsWeaklyContractible.of_leftAnodyneExtensions_const {x : K _⦋0⦌}
    (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ K)) : IsWeaklyContractible K := by
  have := anodyneExtensions.isWeakHomotopyEquivalence
    (leftAnodyneExtensions_le_anodyneExtensions _ hx)
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (const x : Δ[0] ⟶ K)).1 inferInstance

/-- For a left fibration and a shape with a left anodyne vertex, a cocone in the target lifts
uniquely along the diagram. -/
private lemma rlp_coslice_map_of_leftFibration (p : X ⟶ Y) [LeftFibration p] {x : K _⦋0⦌}
    (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ K)) (f : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (coslice.map (p := f) (q := f ≫ p) (𝟙 K) p (Category.id_comp _)) := by
  intro A B i (hi : Mono i)
  have hi' := join.leftAnodyneExtensions_map_id i
    (leftAnodyneExtensions_le_anodyneExtensions _ hx)
  have := hi'.hasLiftingProperty p
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hw := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.w
  rw [coslice.homEquiv_comp_map_id_coe, coslice.homEquiv_comp_coe] at hw
  have sq' : CommSq (coslice.homEquiv a).val (join.map (𝟙 K) i) p (coslice.homEquiv b).val := ⟨hw⟩
  have h : join.inl K B ≫ sq'.lift = f := by
    have ha := (coslice.homEquiv a).property
    rwa [← sq'.fac_left, join.inl_map_assoc, Category.id_comp] at ha
  refine ⟨⟨⟨coslice.homEquiv.symm ⟨sq'.lift, h⟩, ?_, ?_⟩⟩⟩
  · refine coslice.hom_ext ?_
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, sq'.fac_left]
  · refine coslice.hom_ext ?_
    rw [coslice.homEquiv_comp_map_id_coe, Equiv.apply_symm_apply, sq'.fac_right]

/-- **Left fibrations preserve and reflect colimits** of shapes with a left anodyne vertex. -/
theorem isColimitCocone_comp_iff_of_leftFibration (p : X ⟶ Y) [LeftFibration p] {x : K _⦋0⦌}
    (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ K)) (φ : join K Δ[0] ⟶ X) :
    IsColimitCocone (φ ≫ p) ↔ IsColimitCocone φ := by
  let c : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := isInitialVertex_app_iff_of_rlp_monomorphisms
    (rlp_coslice_map_of_leftFibration p hx (join.inl _ _ ≫ φ)) c
  have h₁ : (coslice.objEquiv ((coslice.map (𝟙 K) p (Category.id_comp _)).app _ c)).val =
      φ ≫ p := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, hc]
  rwa [← coslice.isColimit_iff, ← coslice.isColimit_iff, ← isColimitCocone_iff,
    ← isColimitCocone_iff, h₁, hc] at h

/-- Left adjoints preserve colimit cocones. -/
theorem _root_.CategoryTheory.Bicategory.Adjunction.isColimitCocone_comp {C D : QCat.{u}}
    {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G) {φ : join K Δ[0] ⟶ C.obj}
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ F.hom) := by
  let c : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := adj.leftAdjoint_isColimit_map (c := c) ((isColimitCocone_iff_of_eq rfl).1 hφ)
  have h₁ : (coslice.objEquiv ((coslice.map (𝟙 K) F.hom
      (Category.id_comp ((join.inl _ _ ≫ φ) ≫ F.hom))).app _ c)).val = φ ≫ F.hom := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, hc]
  rwa [← isColimitCocone_iff, h₁] at h

variable [S.Quasicategory] [X.Quasicategory] (p : X ⟶ S) [CoCartesianFibration p]

/-- **Limits in the fibres of a coCartesian fibration are limits**, for the
opposites of shapes with a left anodyne vertex. -/
theorem IsLimitCone.comp_fiber_ι {x : K _⦋0⦌}
    (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ K)) {s : S _⦋0⦌}
    {χ : (join K Δ[0]).op ⟶ (fiber p s : SSet)} (hχ : IsLimitCone χ) :
    IsLimitCone (χ ≫ (fiber p s).ι) := by
  let p' := pullback.snd p (sliceModelπ S s)
  let r := pullback.fst p (sliceModelπ S s)
  have sq : IsPullback r p' p (sliceModelπ S s) := IsPullback.of_hasPullback _ _
  have : CoCartesianFibration p' := .of_isPullback sq
  have : RightFibration r := .of_isPullback sq.flip
  have : (pullback p (sliceModelπ S s)).Quasicategory := quasicategory_of_innerFibration r
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_fiber_sliceModelVertex p'
  let e := fiber.isoOfIsPullbackOfEq sq (y := sliceModelVertex s) (z := s)
    (sliceModelπ_app_sliceModelVertex s)
  have he : e.inv ≫ (fiber p' (sliceModelVertex s)).ι ≫ r = (fiber p s).ι := by
    rw [Iso.inv_comp_eq]
    exact (fiber.isoOfIsPullbackOfEq_hom_ι _ _).symm
  obtain ⟨adj'⟩ := QCat.nonempty_adjunction_op adj
  rw [isLimitCone_iff, opTranspose_comp, ← he, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, ← Category.assoc, isColimitCocone_comp_iff_of_leftFibration _ hx]
  exact adj'.isColimitCocone_comp ((isColimitCocone_comp_iff_of_isIso _ _).2 (isLimitCone_iff.1 hχ))

/-- **Fibrewise limits.** If the fibres of a coCartesian fibration `p` have limits of shape `Kᵒᵖ`,
where the inclusion of a vertex of `K` is left anodyne, then `p` has fibrewise limits of this
shape. -/
theorem hasFiberwiseLimits_of_fiber {x : K _⦋0⦌}
    (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ K))
    (H : ∀ (s : S _⦋0⦌) (d : K.op ⟶ (fiber p s : SSet)),
      ∃ χ : (join K Δ[0]).op ⟶ (fiber p s : SSet),
        opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ) :
    HasFiberwiseLimits K p := by
  refine hasFiberwiseLimits_iff.2 fun s d hd ↦ ?_
  obtain ⟨χ, hχ, hχ'⟩ := H s (fiber.lift d p s hd)
  exact ⟨χ ≫ (fiber p s).ι, by rw [reassoc_of% hχ, fiber.lift_ι], hχ'.comp_fiber_ι p hx,
    by rw [Category.assoc, fiber.ι_comp, comp_const]⟩

omit [S.Quasicategory] [X.Quasicategory] [CoCartesianFibration p] in
/-- The inclusions of the fibres of an inner fibration reflect limits of weakly contractible
shapes. -/
theorem isLimitCone_of_comp_fiber_ι [S.Quasicategory] [InnerFibration p] [IsWeaklyContractible K]
    {s : S _⦋0⦌} {χ : (join K Δ[0]).op ⟶ (fiber p s : SSet)}
    (h : IsLimitCone (χ ≫ (fiber p s).ι)) : IsLimitCone χ := by
  rw [isLimitCone_iff, opTranspose_comp] at h
  refine isLimitCone_iff.2 (.of_isPullback ((fiber.isPullback p s).map opFunctor) h ?_ ?_)
  · rw [← opTranspose_comp, stdSimplex.isTerminalObj₀.hom_ext (χ ≫ _)
      (const (yonedaEquiv (𝟙 Δ[0]))), opTranspose_const]
    exact isColimitCocone_const_of_isWeaklyContractible _
  · rw [← Functor.map_comp, ← opTranspose_comp, fiber.ι_comp, comp_const, opTranspose_const]
    exact isColimitCocone_const_of_isWeaklyContractible _

end SSet
