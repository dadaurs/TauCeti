/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.ExteriorDecalage
public import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars

/-!
# Strict exterior powers of a shifted quotient

Let `R → S` be a surjection of commutative rings. For positive `n`, the exterior
power over `R` of the strict model `Γ₀(S[1])` is homotopy equivalent after taking
alternating chains to `S[n]`. We compute the only surviving term by the determinant
over `S`. The flatness hypothesis in DerivedModuleAlgebra §0.17 is essential for
interpreting such a strict calculation as décalage of derived powers over `R`.
-/

public noncomputable section

universe u

open CategoryTheory Limits HomologicalComplex
open scoped DoldKan

namespace AlgebraicTopology.DoldKan.SingleOne

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S))

include h in
private lemma exists_smul_basis_wedge (n : ℕ) (x : ⋀[R]^n (Fin n → S)) :
    ∃ r : R, r • exteriorPower.ιMulti R n (Pi.basisFun S (Fin n)) = x := by
  let f := (Algebra.linearMap R S).compLeft (Fin n)
  have hf : Function.Surjective f := by
    intro v
    choose u hu using fun i ↦ h (v i)
    exact ⟨u, funext hu⟩
  obtain ⟨z, rfl⟩ := exteriorPower.map_surjective hf x
  obtain ⟨r, rfl⟩ := (Pi.basisFun R (Fin n)).exists_smul_ιMulti_eq z
  have e : f ∘ (Pi.basisFun R (Fin n)) = ⇑(Pi.basisFun S (Fin n)) := by
    ext i j
    change algebraMap R S (Pi.basisFun R (Fin n) i j) = _
    simp [Pi.basisFun_apply, Pi.single_apply, apply_ite (algebraMap R S)]
  exact ⟨r, by rw [map_smul, exteriorPower.map_apply_ιMulti, e]⟩

/-- The determinant over `S` identifies `⋀ⁿ_R Sⁿ` with `S` in positive degree.
In degree zero the source is `R` and the comparison is the quotient map. -/
def exteriorQuotientTopEquiv {n : ℕ} (hn : 0 < n) :
    ⋀[R]^n (Fin n → S) ≃ₗ[R] S := by
  let d := (Pi.basisFun S (Fin n)).exteriorPowerTopEquiv.restrictScalars R
  let q := exteriorPower.restrictScalars R S (Fin n → S) n
  refine LinearEquiv.ofBijective (d.toLinearMap.comp q)
    ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),
      d.surjective.comp (exteriorPower.restrictScalars_surjective h n)⟩
  intro x hx
  obtain ⟨r, rfl⟩ := exists_smul_basis_wedge h n x
  let b := ⇑(Pi.basisFun S (Fin n))
  have hw : d.toLinearMap.comp q (exteriorPower.ιMulti R n b) = 1 := by
    change (Pi.basisFun S (Fin n)).exteriorPowerTopEquiv
      (exteriorPower.restrictScalars R S (Fin n → S) n (exteriorPower.ιMulti R n b)) = 1
    rw [exteriorPower.restrictScalars_ιMulti, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti]
    exact Module.Basis.det_self _
  rw [map_smul, hw, Algebra.smul_def, mul_one] at hx
  let i : Fin n := ⟨0, hn⟩
  have hz : r • b i = 0 := by rw [← algebraMap_smul S, hx, zero_smul]
  have ht := (exteriorPower.ιMulti R n).map_update_smul b i r (b i)
  rw [Function.update_eq_self, hz] at ht
  exact ht.symm.trans ((exteriorPower.ιMulti R n).map_coord_zero i (Function.update_self _ _ _))

/-- Strict exterior powers on a shifted quotient ring, in all positive weights. -/
def exteriorQuotientHomotopyEquiv {n : ℕ} (hn : 0 < n) :
    HomotopyEquiv K[exterior (ModuleCat.of R S) n]
      ((single (ModuleCat R) (ComplexShape.down ℕ) n).obj (ModuleCat.of R S)) := by
  have he : Function.Surjective (fun r : R ↦ r • (1 : S)) := by
    simpa only [Algebra.smul_def, mul_one] using h
  exact (exterior (ModuleCat.of R S) n).homotopyEquivNormalizedQuotientComplex.trans <|
    HomotopyEquiv.ofIso (normalizedExteriorIsoOfCyclic (M := ModuleCat.of R S) (1 : S) he n ≪≫
      (single (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
        (exteriorQuotientTopEquiv h hn).toModuleIso)

/-- In particular the strict shifted exterior square over `ℤ` of `ℤ/2` has homology
`ℤ/2` in degree two, even though the coefficient module is not flat over `ℤ`. -/
def exteriorSquareZModTwoHomologyIso :
    K[exterior (ModuleCat.of ℤ (ZMod 2)) 2].homology 2 ≅ ModuleCat.of ℤ (ZMod 2) :=
  (exteriorQuotientHomotopyEquiv (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2)))
    (show 0 < 2 by decide)).toHomologyIso 2 ≪≫
      singleObjHomologySelfIso (ComplexShape.down ℕ) 2 _

end AlgebraicTopology.DoldKan.SingleOne
