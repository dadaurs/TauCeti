/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.LeftComparison
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Representable
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.NaturalTransformation
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence

/-!
# Functors to spaces are locally small

Let `X` be a simplicial set with a small set of simplices. We prove that the quasicategory
`Fun(X, smallSpaces)` of functors from `X` to small spaces is locally small
(`SSet.smallSpaces.isLocallySmall_ihom`).

The natural transformations from `φ` to `F` are the maps over `X` between the left fibrations
classified by `φ` and `F`. Those left fibrations have small sets of simplices, hence so does the
simplicial set of maps between them.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.1.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open TauCeti

namespace SSet

/-- Postcomposition with a map with small fibres has small fibres, on the simplicial set of maps out
of a small simplicial set. -/
lemma HasSmallFibers.ihom_map {R E B : SSet.{u}} [Small.{w} (Σ n : ℕ, R _⦋n⦌)] (p : E ⟶ B)
    [HasSmallFibers.{w} p] : HasSmallFibers.{w} ((ihom R).map p) where
  small := by
    rintro ⟨⟨n⟩⟩ y
    have (m : ℕ) : Small.{w} ((Δ[n] : SSet.{u}) _⦋m⦌) :=
      small_of_injective stdSimplex.objEquiv.injective
    have := small_sigma_tensorObj.{w} (X := R) (Y := Δ[n])
    let b : R ⊗ Δ[n] ⟶ B := uncurry (yonedaEquiv.symm y)
    have h (x : {x : ((ihom R).obj E) _⦋n⦌ // ((ihom R).map p).app _ x = y}) :
        uncurry (yonedaEquiv.symm x.val) ≫ p = b := by
      rw [← uncurry_natural_right, yonedaEquiv_symm_comp]
      exact congrArg (fun z ↦ uncurry (yonedaEquiv.symm z)) x.property
    have (s : Σ m : ℕ, (R ⊗ Δ[n]) _⦋m⦌) := HasSmallFibers.small.{w} p _ (b.app _ s.2)
    refine small_of_injective
      (β := ∀ s : Σ m : ℕ, (R ⊗ Δ[n]) _⦋m⦌, {e : E _⦋s.1⦌ // p.app _ e = b.app _ s.2})
      (f := fun x s ↦ ⟨(uncurry (yonedaEquiv.symm x.val)).app _ s.2, congr($(h x).app _ s.2)⟩)
      fun x x' hx ↦ Subtype.ext (yonedaEquiv.symm.injective (uncurry_injective ?_))
    ext ⟨⟨m⟩⟩ s
    exact congrArg Subtype.val (congrFun hx ⟨m, s⟩)

namespace smallSpaces

/-- The quasicategory of functors from a small simplicial set to small spaces is locally small. -/
theorem isLocallySmall_ihom (X : SSet.{w + 1}) [Small.{w} (Σ n : ℕ, X _⦋n⦌)] :
    IsLocallySmall.{w} ((ihom X).obj smallSpaces.{w}) where
  hasSmallSpaceModel x F := by
    obtain ⟨φ, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective x
    let P := (ihom X).obj smallSpaces.{w}
    have : Quasicategory P := inferInstance
    let R : SSet := (fibration φ).total
    have : Small.{w} (Σ n : ℕ, R _⦋n⦌) := small_sigma_of_hasSmallFibers (fibration φ).proj
    -- The initial vertex of `homTotal φ`.
    let v : Δ[0] ⟶ homTotal φ := homTotal.lift (yonedaEquiv.symm ((ihomObj₀Equiv _ _).symm φ))
      (fst _ _ ≫ totalMap φ (𝟙 _) (Category.comp_id _)) (by
        have h := totalMap_proj φ (𝟙 _) (Category.comp_id _)
        rw [Category.assoc, h, yonedaEquiv_symm_ihomObj₀Equiv_symm, uncurry_curry,
          whiskerRight_fst_assoc])
    have hv : (homTotal.proj φ).app _ (yonedaEquiv v) = (ihomObj₀Equiv _ _).symm φ := by
      rw [← yonedaEquiv_comp, homTotal.lift_proj, Equiv.apply_symm_apply]
    have hi : IsInitialVertex (yonedaEquiv v) := by
      refine isInitialVertex_homTotal φ hv ?_
      have hc : v = const (yonedaEquiv v) := by
        rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      have h : lift (𝟙 R) (const (yonedaEquiv v)) =
          lift (𝟙 R) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ R ◁ v := by
        rw [lift_whiskerLeft, hc, comp_const, ← hc]
      rw [h, Category.assoc, homTotal.whiskerLeft_lift_ev, lift_fst_assoc, Category.id_comp]
    have hs := hi.hasTrivialFibrationSpan_cosliceModelπ (homTotal.proj φ)
    rw [hv] at hs
    obtain ⟨e, he, h⟩ := hs.exists_isWeakHomotopyEquivalence_fiber_map
    have := HasSmallFibers.ihom_map.{w} (R := R) universalProj.{w}
    have : HasSmallFibers.{w} (homTotal.proj φ) := .of_isPullback (homTotal.isPullback φ)
    have := small_sigma_stdSimplex.{w, w + 1} 0
    have : Small.{w} (Σ n : ℕ, (fiber (homTotal.proj φ) F : SSet) _⦋n⦌) := by
      have : HasSmallFibers.{w}
          (stdSimplex.isTerminalObj₀.from (fiber (homTotal.proj φ) F : SSet)) :=
        .of_isPullback (fiber.isPullback (homTotal.proj φ) F)
      exact small_sigma_of_hasSmallFibers (stdSimplex.isTerminalObj₀.from _)
    have : KanComplex (fiber (homTotal.proj φ) F : SSet) := fiber.kanComplex_of_leftFibration _ _
    have := h F
    rw [hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (rightMappingSpace.toMappingSpace _ _),
      ← hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (leftMappingSpace.toMappingSpace _ _),
      ← hasSmallSpaceModel_iff_of_iso (leftMappingSpace.cosliceModelFiberIso _ _),
      ← hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (fiber.map e he F)]
    exact hasSmallSpaceModel_of_small

end smallSpaces

end SSet
