/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.RingTheory.Prismatic.Relative.Bockstein

/-!
# Computing the prismatic Bockstein on cochains

The Bockstein sends a class represented by the reduction of a cochain `x` to the reduction
of `y` if the coboundary of `x` is `d • y` for the chosen generator `d`. Every reduced
cocycle has such a lift. The quotient `y` is unique for each lift and is itself a cocycle.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v w

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type w}
  {s : σ → R} (X : CechDiagram P s) (d : P.Orientation)

theorem multiplyMap_apply (n : ℕ) (x : X.complex.X n) :
    ((X.multiplyMap d).f n).hom x = d.gen • x := rfl

/-- The generator acts injectively on the cochains in every degree. -/
theorem smul_injective (n : ℕ) : Function.Injective (fun x : X.complex.X n ↦ d.gen • x) :=
  (d.mapHom (X.term n).obj.base).isRegular.left

/-- Dividing the differential by the generator gives an integral cocycle. -/
theorem d_eq_zero_of_d_eq_smul {n : ℕ} (x : X.complex.X n) (y : X.complex.X (n + 1))
    (hxy : (X.complex.d n (n + 1)).hom x = d.gen • y) :
    (X.complex.d (n + 1) (n + 2)).hom y = 0 := by
  apply X.smul_injective d _
  change d.gen • _ = d.gen • (0 : X.complex.X (n + 2))
  rw [← map_smul, ← hxy, smul_zero]
  exact X.complex.d_comp_d_apply _ _ _ x

/-- Given any integral lift of a reduced cocycle, its differential can be uniquely
divided by the chosen generator. -/
theorem existsUnique_divided_d {n : ℕ} (z : X.reducedComplex.cycles n) (x : X.complex.X n)
    (hx : (X.reductionMap.f n).hom x = (X.reducedComplex.iCycles n).hom z) :
    ∃! y : X.complex.X (n + 1), (X.complex.d n (n + 1)).hom x = d.gen • y := by
  have h := (shortExact_iff_degreewise_shortExact _).mp
    (X.shortExact_coefficientSequence d) (n + 1)
  have hz : (X.reductionMap.f (n + 1)).hom ((X.complex.d n (n + 1)).hom x) = 0 := by
    rw [← Hom.comm_apply, hx]
    exact X.reducedComplex.moduleCat_d_iCycles_apply n (n + 1) z
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp h.exact _ hz
  exact ⟨y, hy.symm, fun y' h' ↦ X.smul_injective d _ (h'.symm.trans hy.symm)⟩

/-- A cocycle lifts to a pair of cochains related by the divided differential. -/
theorem exists_bockstein_lift {n : ℕ} (z : X.reducedComplex.cycles n) :
    ∃ (x : X.complex.X n) (y : X.complex.X (n + 1)),
      (X.reductionMap.f n).hom x = (X.reducedComplex.iCycles n).hom z ∧
      (X.complex.d n (n + 1)).hom x = d.gen • y := by
  have h := (shortExact_iff_degreewise_shortExact _).mp (X.shortExact_coefficientSequence d) n
  have hs : Function.Surjective (X.reductionMap.f n).hom :=
    (ModuleCat.epi_iff_surjective _).mp h.epi_g
  obtain ⟨x, hx⟩ := hs ((X.reducedComplex.iCycles n).hom z)
  obtain ⟨y, hy, _⟩ := X.existsUnique_divided_d d z x hx
  exact ⟨x, y, hx, hy⟩

/-- The value of the connecting homomorphism for a chosen lift. -/
theorem connecting_homologyπ {n : ℕ} (z : X.reducedComplex.cycles n)
    (x : X.complex.X n) (y : X.complex.X (n + 1))
    (hx : (X.reductionMap.f n).hom x = (X.reducedComplex.iCycles n).hom z)
    (hxy : (X.complex.d n (n + 1)).hom x = d.gen • y) :
    (X.connecting d n).hom ((X.reducedComplex.homologyπ n).hom z) =
      (X.complex.homologyπ (n + 1)).hom
        (X.complex.moduleCatCyclesMk y (n + 2) (by simp) (X.d_eq_zero_of_d_eq_smul d x y hxy)) := by
  refine (X.shortExact_coefficientSequence d).moduleCat_δ_homologyπ
    n (n + 1) rfl z x hx _ ?_
  change ((X.multiplyMap d).f (n + 1)).hom ((X.complex.iCycles (n + 1)).hom _) =
    (X.complex.d n (n + 1)).hom x
  rw [iCycles_moduleCatCyclesMk, multiplyMap_apply, hxy]

/-- The formula `β [x mod d] = [y mod d]` when the coboundary of `x` is `d • y`. -/
theorem bockstein_homologyπ {n : ℕ} (z : X.reducedComplex.cycles n)
    (w : X.reducedComplex.cycles (n + 1)) (x : X.complex.X n) (y : X.complex.X (n + 1))
    (hx : (X.reductionMap.f n).hom x = (X.reducedComplex.iCycles n).hom z)
    (hy : (X.reductionMap.f (n + 1)).hom y = (X.reducedComplex.iCycles (n + 1)).hom w)
    (hxy : (X.complex.d n (n + 1)).hom x = d.gen • y) :
    (X.bockstein d n).hom ((X.reducedComplex.homologyπ n).hom z) =
      (X.reducedComplex.homologyπ (n + 1)).hom w := by
  rw [bockstein, ModuleCat.hom_comp, LinearMap.comp_apply, X.connecting_homologyπ d z x y hx hxy,
    homologyMap_homologyπ_moduleCatCyclesMk]
  congr 1
  apply X.reducedComplex.moduleCat_iCycles_injective
  rw [iCycles_moduleCatCyclesMk, hy]

/-- The two representatives and integral lifts needed to calculate a Bockstein. -/
theorem exists_bockstein_pair {n : ℕ} (a : X.reducedComplex.homology n) :
    ∃ (z : X.reducedComplex.cycles n) (w : X.reducedComplex.cycles (n + 1))
      (x : X.complex.X n) (y : X.complex.X (n + 1)),
      (X.reducedComplex.homologyπ n).hom z = a ∧
      (X.reducedComplex.homologyπ (n + 1)).hom w = (X.bockstein d n).hom a ∧
      (X.reductionMap.f n).hom x = (X.reducedComplex.iCycles n).hom z ∧
      (X.reductionMap.f (n + 1)).hom y = (X.reducedComplex.iCycles (n + 1)).hom w ∧
      (X.complex.d n (n + 1)).hom x = d.gen • y := by
  obtain ⟨z, rfl⟩ := X.reducedComplex.moduleCat_homologyπ_surjective n a
  obtain ⟨x, y, hx, hxy⟩ := X.exists_bockstein_lift d z
  let w := X.complex.moduleCatCyclesMk y (n + 2) (by simp) (X.d_eq_zero_of_d_eq_smul d x y hxy)
  have hy : (X.reductionMap.f (n + 1)).hom y =
      (X.reducedComplex.iCycles (n + 1)).hom ((cyclesMap X.reductionMap (n + 1)).hom w) := by
    unfold w
    rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk]
  exact ⟨z, _, x, y, rfl, (X.bockstein_homologyπ d z _ x y hx hy hxy).symm, hx, hy, hxy⟩

end TauCeti.Prism.Relative.CechDiagram
