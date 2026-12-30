/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pushforward
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationTransport
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Transport of base changes preserves realizations

Let `p : X ⟶ T` be a coCartesian fibration which has fibrewise realizations, and let `Y` and `Y'` be
its base changes along two maps `j` and `j'`. A functor `F : Y ⟶ Y'` which is the transport along a
natural transformation from `j` to `j'` preserves realizations in the fibres.

## Main results

* `SSet.HasFiberwiseRealizations.isColimitCocone_comp_of_transport`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.3.1.9 and 4.3.1.10.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.HasFiberwiseRealizations

variable {X T Z Y Y' : SSet.{u}} {p : X ⟶ T} {j j' : Z ⟶ T} {ι : Y ⟶ X} {π : Y ⟶ Z}
  {ι' : Y' ⟶ X} {π' : Y' ⟶ Z} [T.Quasicategory] [Z.Quasicategory]

/-- The projections of a base change preserve realizations in the fibres. -/
theorem isColimitCocone_comp_of_isPullback [InnerFibration p] (hp : HasFiberwiseRealizations p)
    (h : IsPullback ι π p j) {φ : join simplicialShape.{u} Δ[0] ⟶ Y} {z : Z _⦋0⦌}
    (hz : φ ≫ π = const z) (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ ι) := by
  have : InnerFibration π := .of_isPullback h
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have : Y.Quasicategory := quasicategory_of_innerFibration π
  obtain ⟨ψ, hψd, hψ, hψp⟩ := hasFiberwiseColimits_iff.1 hp (j.app _ z) (join.inl _ _ ≫ φ ≫ ι) (by
    rw [Category.assoc, Category.assoc, h.w, reassoc_of% hz, const_comp, comp_const])
  have w : ψ ≫ p = const z ≫ j := by rw [hψp, const_comp]
  have h₁ : h.lift _ _ w ≫ ι = ψ := h.lift_fst _ _ w
  have h₂ : h.lift _ _ w ≫ π = const z := h.lift_snd _ _ w
  refine IsColimitCocone.comp_of_comp (φ := h.lift _ _ w) (.of_isPullback h (by rwa [h₁]) ?_ ?_) hφ
    (h.hom_ext ?_ ?_) (by rwa [h₁])
  · rw [h₂]
    exact simplicialShape.isColimitCocone_const _
  · rw [reassoc_of% h₁, hψp]
    exact simplicialShape.isColimitCocone_const _
  · rw [Category.assoc, h₁, hψd, Category.assoc]
  · rw [Category.assoc, h₂, Category.assoc, hz]

/-- **Transport of base changes preserves realizations in the fibres.** -/
theorem isColimitCocone_comp_of_transport [CoCartesianFibration p]
    (hp : HasFiberwiseRealizations p) (h : IsPullback ι π p j) (h' : IsPullback ι' π' p j')
    {J : Homotopy j j'} {F : Y ⟶ Y'} (hF : F ≫ π' = π) {H : Homotopy ι (F ≫ ι')}
    (hH : H.h ≫ p = π ▷ _ ≫ J.h) (hc : ∀ y, (H.component y).IsCoCartesian p)
    {φ : join simplicialShape.{u} Δ[0] ⟶ Y} {z : Z _⦋0⦌} (hz : φ ≫ π = const z)
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ F) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hψ := hp.isColimitCocone_comp_of_isPullback h hz hφ
  have hψp : (φ ≫ ι) ≫ p = const (j.app _ z) := by
    rw [Category.assoc, h.w, reassoc_of% hz, const_comp]
  have hgp : (φ ≫ F ≫ ι') ≫ p = const (j'.app _ z) := by
    rw [Category.assoc, Category.assoc, h'.w, reassoc_of% hF, reassoc_of% hz, const_comp]
  let ψ₀ := fiber.lift (φ ≫ ι) p _ hψp
  let g₀ := fiber.lift (φ ≫ F ≫ ι') p _ hgp
  have hψ₀ : ψ₀ ≫ (fiber p _).ι = φ ≫ ι := fiber.lift_ι _ _ _ _
  have hg₀ : g₀ ≫ (fiber p _).ι = φ ≫ F ≫ ι' := fiber.lift_ι _ _ _ _
  obtain ⟨t⟩ := CoCartesianFibration.exists_transport p (J.component z)
  have hg : IsCoCartesianPushforward p (J.component z) (ψ₀ ≫ (fiber p _).ι) g₀ := by
    refine ⟨.mk' (φ ▷ _ ≫ H.h) (by rw [ι₀_comp_assoc, H.h₀, hψ₀])
      (by rw [ι₁_comp_assoc, H.h₁, hg₀]), ?_, fun x ↦ ?_⟩
    · rw [Homotopy.mk'_h, Category.assoc, hH, ← comp_whiskerRight_assoc, hz, J.component_edge,
        Equiv.symm_apply_apply, comp_lift_assoc, comp_const, Category.comp_id]
      exact congrArg (· ≫ J.h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    · refine (hc (φ.app _ x)).of_edge_eq ?_
      rw [Homotopy.component_edge, Homotopy.mk'_h, Edge.mk'_edge, lift_whiskerRight_assoc,
        const_comp]
  have h₁ := (EquivalentFunctors.isColimitCocone_iff
    (hg.equivalentFunctors (t.isCoCartesianPushforward ψ₀))).2
    (hp.isColimitCocone_comp_transport t (isColimitCocone_of_comp_fiber_ι (hψ₀ ▸ hψ)))
  have h₂ := hp.isColimitCocone_comp_fiber_ι h₁
  rw [hg₀] at h₂
  refine .of_isPullback h' (by rwa [Category.assoc]) ?_ ?_
  · rw [Category.assoc, hF, hz]
    exact simplicialShape.isColimitCocone_const _
  · simp only [Category.assoc] at hgp ⊢
    rw [hgp]
    exact simplicialShape.isColimitCocone_const _

end SSet.HasFiberwiseRealizations
