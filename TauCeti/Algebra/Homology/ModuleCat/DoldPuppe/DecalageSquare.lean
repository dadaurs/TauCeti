/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DoldPuppe.Decalage
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.DecalageSquare
public import TauCeti.LinearAlgebra.ExteriorPower.DividedSquare
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Integral décalage for the exterior square of a shifted projective module

For projective `M`, the kernel of `M ⊗ M → ⋀² M` identifies with `Γ² M`.
The normalized complex of the strict shifted exterior square has this kernel as
its degree-two cycles, and no other homology. Mapping these cycles back into
the alternating face complex gives a quasi-isomorphism `Γ²(M)[2] → L⋀²(M[1])`.
The derived comparison is in cohomological degree `-2`.
-/

public noncomputable section

universe u w

open CategoryTheory Limits HomologicalComplex
open scoped DoldKan

namespace AlgebraicTopology.DoldKan.SingleOne

section

variable {C : Type*} [Category* C] [Abelian C] {L : ChainComplex C ℕ}
  {A : C} {n : ℕ} (e : A ≅ L.cycles n)

private def fromCyclesIso :
    (single C (.down ℕ) n).obj A ⟶ L :=
  mkHomFromSingle (e.hom ≫ L.iCycles n) (by intro k _; rw [Category.assoc, iCycles_d, comp_zero])

private lemma quasiIso_fromCyclesIso (h : L.d (n + 1) n = 0)
    (hz : ∀ k, k ≠ n → IsZero (L.homology k)) : QuasiIso (fromCyclesIso e) := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = n
  · subst i
    have he : cyclesMap (fromCyclesIso e) n = (singleObjCyclesSelfIso (.down ℕ) n A).hom ≫
        e.hom := by
      rw [← cancel_mono (L.iCycles n), cyclesMap_i, fromCyclesIso, mkHomFromSingle_f,
        singleObjCyclesSelfIso_hom, Category.assoc, Category.assoc]
    have hπ := L.isIso_homologyπ (n + 1) n (by simp) h
    have hs := ((single C (.down ℕ) n).obj A).isIso_homologyπ (n + 1) n (by simp) rfl
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hcomp : IsIso (((single C (.down ℕ) n).obj A).homologyπ n ≫
        homologyMap (fromCyclesIso e) n) := by
      rw [homologyπ_naturality, he]
      infer_instance
    exact IsIso.of_isIso_comp_left (((single C (.down ℕ) n).obj A).homologyπ n) _
  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hi), exactAt_iff_isZero_homology]
    exact hz i hi

end

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- The strict shifted exterior square has a quasi-isomorphism from the kernel of
the wedge projection in degree two, over any base ring. -/
def exteriorSquareKernelMap :
    (single (ModuleCat R) (.down ℕ) 2).obj
      (ModuleCat.of R (LinearMap.ker (exteriorPower.wedgeTwo (R := R) (M := M)))) ⟶
        (exterior M 2).normalizedQuotientComplex :=
  let L := (exterior M 2).normalizedQuotientComplex
  fromCyclesIso ((exteriorSquareCyclesEquiv M).toModuleIso ≪≫
    (L.sc' 3 2 1).moduleCatCyclesIso.symm ≪≫ (L.cyclesIsoSc' 3 2 1 (by simp) (by simp)).symm)

instance quasiIso_exteriorSquareKernelMap : QuasiIso (exteriorSquareKernelMap M) := by
  apply quasiIso_fromCyclesIso
  · exact (isZero_normalized_exterior_of_lt M (show 2 < 3 by decide)).eq_of_src _ _
  · intro k hk
    exact ((exterior M 2).homotopyEquivNormalizedQuotientComplex.toHomologyIso k).isZero_iff.mp
      (isZero_homology_exterior_square M hk)

variable [Module.Projective R M]

/-- The degree-two homology of the strict shifted exterior square is the divided square. -/
def exteriorSquareDecalageIso : K[exterior M 2].homology 2 ≅ M.dividedPower 2 :=
  exteriorSquareHomologyIso M ≪≫ (exteriorPower.wedgeTwoKerEquiv R M).toModuleIso

/-- The integral comparison `Γ²(M)[2] → L⋀²(M[1])` on the Dold–Kan model. -/
def exteriorSquareDecalageMap :
    (single (ModuleCat R) (.down ℕ) 2).obj (M.dividedPower 2) ⟶ K[exterior M 2] :=
  ((single (ModuleCat R) (.down ℕ) 2).mapIso
    (exteriorPower.wedgeTwoKerEquiv R M).symm.toModuleIso).hom ≫
      exteriorSquareKernelMap M ≫ (exterior M 2).homotopyEquivNormalizedQuotientComplex.inv

instance quasiIso_exteriorSquareDecalageMap : QuasiIso (exteriorSquareDecalageMap M) := by
  have := (exterior M 2).homotopyEquivNormalizedQuotientComplex.quasiIso_inv
  unfold exteriorSquareDecalageMap
  infer_instance

end AlgebraicTopology.DoldKan.SingleOne

open DerivedCategory DerivedCategory.Connective AlgebraicTopology.DoldKan.SingleOne

namespace TauCeti.DerivedDeRham

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived exterior square of a shifted projective module is its divided square
in cohomological degree `-2`. -/
def derivedExteriorSquareShiftedIso (M : ModuleCat.{u} R) [Module.Projective R M] :
    (derivedExteriorPower R 2).obj (shifted M 1) ≅
      (singleFunctor (ModuleCat R) (-2)).obj (M.dividedPower 2) :=
  (shiftedResolution M 1).doldPuppeIso (ModuleCat.exteriorPower.functor R 2) ≪≫
    (asIso (Q.map (HomologicalComplex.extendMap (exteriorSquareDecalageMap M)
      ComplexShape.embeddingDownNat))).symm ≪≫ ofChainsSingleIso _ 2

/-- Exterior décalage in weight two on any discrete projective module. -/
def exteriorDecalageSquare (M : ModuleCat.{u} R) [Module.Projective R M] :
    (derivedExteriorPower R 2).obj (suspension (shifted M 0)) ≅
      ((derivedDividedPower R 2).obj (shifted M 0))⟦(2 : ℤ)⟧ :=
  (derivedExteriorPower R 2).mapIso (suspensionShiftedZeroIso M) ≪≫
    derivedExteriorSquareShiftedIso R M ≪≫
    ((singleFunctors _).shiftIso (2 : ℤ) (-2) 0 (by decide)).symm.app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      (projectiveIso (ModuleCat.dividedPower.functor R 2) M).symm

end TauCeti.DerivedDeRham
