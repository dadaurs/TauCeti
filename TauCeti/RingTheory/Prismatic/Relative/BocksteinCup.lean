/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Relative.BocksteinLift
public import TauCeti.RingTheory.Prismatic.Relative.Cup

/-!
# The Leibniz rule for the prismatic Bockstein

Lift the two cocycles separately and divide the differential of their cup product by the
orientation. Its two signed summands reduce to the two products in the Leibniz formula.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s) (d : P.Orientation)

/-- The reduced cup product of cocycles. -/
abbrev reducedCyclesCup (i j n : ℕ) (h : i + j = n) :
    X.reducedComplex.cycles i →ₗ[A] X.reducedComplex.cycles j →ₗ[A]
      X.reducedComplex.cycles n :=
  TauCeti.CochainComplex.moduleCatCyclesMap₂
    X.reducedCupCochain X.reducedAlgebra.mulPairing.d_cupBilin i j n h

theorem iCycles_reducedCyclesCup {i j n : ℕ} (h : i + j = n)
    (a : X.reducedComplex.cycles i) (b : X.reducedComplex.cycles j) :
    (X.reducedComplex.iCycles n).hom (X.reducedCyclesCup i j n h a b) =
      X.reducedCupCochain i j n h ((X.reducedComplex.iCycles i).hom a)
        ((X.reducedComplex.iCycles j).hom b) :=
  TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂
    X.reducedCupCochain X.reducedAlgebra.mulPairing.d_cupBilin i j n h a b

theorem reducedCup_homologyπ {i j n : ℕ} (h : i + j = n)
    (a : X.reducedComplex.cycles i) (b : X.reducedComplex.cycles j) :
    X.reducedCup i j n h ((X.reducedComplex.homologyπ i).hom a)
      ((X.reducedComplex.homologyπ j).hom b) =
      (X.reducedComplex.homologyπ n).hom (X.reducedCyclesCup i j n h a b) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ
    X.reducedCupCochain X.reducedAlgebra.mulPairing.d_cupBilin i j n h a b

theorem d_cupCochain {i j n : ℕ} (h : i + j = n) (x : X.complex.X i) (y : X.complex.X j) :
    (X.complex.d n (n + 1)).hom (X.cupCochain i j n h x y) =
      X.cupCochain (i + 1) j (n + 1) (by omega) ((X.complex.d i (i + 1)).hom x) y +
      (-1 : ℤ) ^ i • X.cupCochain i (j + 1) (n + 1) (by omega) x
        ((X.complex.d j (j + 1)).hom y) :=
  X.algebra.mulPairing.d_cupBilin i j n h x y

/-- The prismatic Bockstein is a graded derivation. -/
theorem bockstein_reducedCup {i j n : ℕ} (h : i + j = n)
    (a : X.reducedComplex.homology i) (b : X.reducedComplex.homology j) :
    (X.bockstein d n).hom (X.reducedCup i j n h a b) =
      X.reducedCup (i + 1) j (n + 1) (by omega) ((X.bockstein d i).hom a) b +
      (-1 : ℤ) ^ i • X.reducedCup i (j + 1) (n + 1) (by omega) a ((X.bockstein d j).hom b) := by
  obtain ⟨z, w, x, y, hz, hw, hx, hy, hxy⟩ := X.exists_bockstein_pair d a
  obtain ⟨z', w', x', y', hz', hw', hx', hy', hxy'⟩ := X.exists_bockstein_pair d b
  rw [← hw, ← hw', ← hz, ← hz', reducedCup_homologyπ, reducedCup_homologyπ,
    reducedCup_homologyπ, ← map_zsmul, ← map_add]
  refine X.bockstein_homologyπ d _ _ (X.cupCochain i j n h x x')
    (X.cupCochain (i + 1) j (n + 1) (by omega) y x' +
      (-1 : ℤ) ^ i • X.cupCochain i (j + 1) (n + 1) (by omega) x y') ?_ ?_ ?_
  · rw [reductionMap_cupCochain, hx, hx', iCycles_reducedCyclesCup]
  · rw [map_add, map_zsmul, reductionMap_cupCochain, reductionMap_cupCochain, hy, hx', hx, hy',
      map_add, map_zsmul, iCycles_reducedCyclesCup, iCycles_reducedCyclesCup]
  · rw [d_cupCochain, hxy, hxy', map_smul, LinearMap.smul_apply, map_smul, smul_add,
      smul_comm d.gen]

end TauCeti.Prism.Relative.CechDiagram
