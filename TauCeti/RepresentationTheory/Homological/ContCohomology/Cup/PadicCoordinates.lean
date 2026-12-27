/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Alternating
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicDivided
public import TauCeti.RingTheory.KoszulComplex.ZeroOperators

/-!
# Cup products in coordinates for p-adic lattices with trivial action

The alternating coordinates of a class of the principal décalage are
well defined whenever the coordinate differences vanish. For a pairing
of trivial representations their product has the usual exterior signs.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory HomologicalComplex CochainComplex TopRep TauCeti.ExteriorAlgebra

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  {a : R} {M : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  (hM : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × M.V ↦ M.ρ q.1 q.2)
  (ha : IsSMulRegular M.V a) (ht : ∀ g x, M.ρ g x = x)

local notation "E" => continuousDecalage hM ha

/-- The alternating coordinates with zero action differences. -/
def trivialEvaluation : (E) ⟶ zeroOperatorKoszul R (Fin d) M.V :=
  continuousDividedMap p d M hM ha (fun _ ↦ 0) (fun _ _ _ ↦ Commute.zero_left _)
    (fun i ↦ by
      rw [smul_zero]
      apply LinearMap.ext
      intro x
      exact sub_eq_zero.mpr (ht _ x))

/-- Coordinates of cohomology classes indexed by finite sets of directions. -/
def classCoordinates (q : ℕ) :
    (E).homology (q : ℤ) ⟶ (zeroOperatorKoszul R (Fin d) M.V).X (q : ℤ) :=
  homologyMap (trivialEvaluation p d hM ha ht) (q : ℤ) ≫ (zeroOperatorHomology (q : ℤ)).hom

theorem classCoordinates_cycle (q : ℕ) (x : (E).cycles (q : ℤ)) (J : Finset (Fin d)) :
    (classCoordinates p d hM ha ht q ((E).homologyπ (q : ℤ) x)).val J =
      alternatingEval (padicDirection p d) q
        (decalageCoord (regular_continuousCochains_extend hM ha) q ((E).iCycles q x)) J := by
  unfold classCoordinates
  erw [← ModuleCat.comp_apply, ← Category.assoc, homologyπ_naturality, Category.assoc,
    homologyπ_zeroOperatorHomology, cyclesMap_i, ModuleCat.comp_apply, decalageCoord_apply]
  unfold trivialEvaluation
  exact continuousDividedMap_apply p d M hM ha _ _ _ q _ J

theorem isIso_classCoordinates (h : QuasiIso (continuousKoszulMap p d M hM)) (q : ℕ) :
    IsIso (classCoordinates p d hM ha ht q) := by
  have e : QuasiIso (trivialEvaluation p d hM ha ht) := by
    unfold trivialEvaluation
    exact quasiIso_continuousDividedMap p d M hM ha _ _ _ h
  unfold classCoordinates
  infer_instance


variable {Y Z : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  (P : TopPairing M Y Z)
  (hY : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × Z.V ↦ Z.ρ q.1 q.2)
  (hy : IsSMulRegular Y.V a) (hz : IsSMulRegular Z.V a)
  (ty : ∀ g x, Y.ρ g x = x) (tz : ∀ g x, Z.ρ g x = x)

theorem classCoordinates_cup (m n : ℕ)
    (x : (E).homology (m : ℤ)) (y : (continuousDecalage hY hy).homology (n : ℤ))
    (J : Finset (Fin d)) :
    (classCoordinates p d hZ hz tz (m + n)
      (P.decalageCup hM hY hZ ha hy hz m n x y)).val J =
      ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
        P.bil ((classCoordinates p d hM ha ht m x).val (J \ T))
          ((classCoordinates p d hY hy ty n y).val T) := by
  obtain ⟨x, rfl⟩ := (E).moduleCat_homologyπ_surjective _ x
  obtain ⟨y, rfl⟩ := (continuousDecalage hY hy).moduleCat_homologyπ_surjective _ y
  rw [P.decalageCup_homologyπ, classCoordinates_cycle, P.iCycles_decalageCupCycles,
    P.alternatingEval_decalageCup hM hY hZ (padicDirection p d) (fun _ _ _ ↦ Commute.all ..)]
  simp only [ty, classCoordinates_cycle]

end TauCeti.IntegerLattice
