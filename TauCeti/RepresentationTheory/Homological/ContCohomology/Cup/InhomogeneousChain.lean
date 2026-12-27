/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison

/-!
# Continuous cup products in inhomogeneous coordinates

Transport the Alexander–Whitney operation along homogenization. The resulting
bilinear maps satisfy the signed Leibniz identity for the inhomogeneous differential.
-/

public noncomputable section

namespace TauCeti.TopPairing

open TopRep CategoryTheory HomologicalComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{max v w} k G} (P : TopPairing X Y Z)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)

local notation "K" => continuousInhomogeneousCochains
local notation "E" => homogeneousCochainsLinearEquiv

/-- Continuous inhomogeneous cochain pairing, computed by homogenization. -/
def inhomCup (m n : ℕ) :
    (K X hX).X m →ₗ[k] (K Y hY).X n →ₗ[k] (K Z hZ).X (m + n) :=
  (((P.cupCochain m n).comp (E X hX m).symm.toLinearMap).compl₂
    (E Y hY n).symm.toLinearMap).compr₂ (E Z hZ (m + n)).toLinearMap

theorem inhomCup_apply (m n : ℕ) (x : (K X hX).X m) (y : (K Y hY).X n) :
    P.inhomCup hX hY hZ m n x y =
      E Z hZ (m + n) (P.cupCochain m n ((E X hX m).symm x) ((E Y hY n).symm y)) :=
  (rfl)

private theorem cast_eq {i j : ℕ} (h : i = j) (x : (homogeneousCochains X).X i) :
    E X hX j (((homogeneousCochains X).XIsoOfEq h).hom x) =
      ((K X hX).XIsoOfEq h).hom (E X hX i x) := by
  subst j
  rfl

private theorem diff_eq (n : ℕ) (x : (homogeneousCochains X).X n) :
    (K X hX).d n (n + 1) (E X hX n x) =
      E X hX (n + 1) (((homogeneousCochains X).d n (n + 1)).hom x) := by
  rw [← continuousInhomogeneousCochainsIso_inv_f_apply,
    ← continuousInhomogeneousCochainsIso_inv_f_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((continuousInhomogeneousCochainsIso X hX).inv.comm n (n + 1))) x

theorem inhomCup_leibniz (m n : ℕ) (x : (K X hX).X m) (y : (K Y hY).X n) :
    (K Z hZ).d (m + n) (m + n + 1) (P.inhomCup hX hY hZ m n x y) =
      ((K Z hZ).XIsoOfEq (by omega : m + 1 + n = m + n + 1)).hom
        (P.inhomCup hX hY hZ (m + 1) n ((K X hX).d m (m + 1) x) y) +
      (-1 : k) ^ m • P.inhomCup hX hY hZ m (n + 1) x ((K Y hY).d n (n + 1) y) := by
  obtain ⟨x, rfl⟩ := (E X hX m).surjective x
  obtain ⟨y, rfl⟩ := (E Y hY n).surjective y
  rw [inhomCup_apply, diff_eq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    cupCochain_leibniz, map_add, map_smul, cast_eq, inhomCup_apply, inhomCup_apply,
    diff_eq, diff_eq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The homogeneous cocycle corresponding to an inhomogeneous cocycle. -/
def homogenizeCycle (m : ℕ) (x : (K X hX).cycles m) : (homogeneousCochains X).cycles m :=
  (homogeneousCochains X).cyclesMkOfEq ((E X hX m).symm ((K X hX).iCycles m x))
    (m + 1) (CochainComplex.next ℕ m) (by
      apply (E X hX (m + 1)).injective
      rw [map_zero, ← diff_eq, LinearEquiv.apply_symm_apply]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        ((K X hX).iCycles_d m (m + 1))) x)

theorem iCycles_homogenizeCycle (m : ℕ) (x : (K X hX).cycles m) :
    (homogeneousCochains X).iCycles m (homogenizeCycle hX m x) =
      (E X hX m).symm ((K X hX).iCycles m x) := by
  rw [homogenizeCycle, iCycles_cyclesMkOfEq]

/-- Under the standard comparison, any cocycle represented by the inhomogeneous
product represents the continuous cup of the two classes. -/
theorem cup_inhomogeneous_classes (m n : ℕ)
    (x : (K X hX).cycles m) (y : (K Y hY).cycles n) (z : (K Z hZ).cycles (m + n))
    (h : (K Z hZ).iCycles (m + n) z =
      P.inhomCup hX hY hZ m n ((K X hX).iCycles m x) ((K Y hY).iCycles n y)) :
    P.cup m n
      ((continuousInhomogeneousCochainsHomologyIso X hX m).hom ((K X hX).homologyπ m x))
      ((continuousInhomogeneousCochainsHomologyIso Y hY n).hom ((K Y hY).homologyπ n y)) =
    (continuousInhomogeneousCochainsHomologyIso Z hZ (m + n)).hom
      ((K Z hZ).homologyπ (m + n) z) := by
  have hx := continuousInhomogeneousCochainsHomologyIso_hom_homologyπ hX m x
    (homogenizeCycle hX m x) (by
      exact (congrArg (E X hX m) (iCycles_homogenizeCycle hX m x)).trans
        ((E X hX m).apply_symm_apply _) |>.symm)
  have hy := continuousInhomogeneousCochainsHomologyIso_hom_homologyπ hY n y
    (homogenizeCycle hY n y) (by
      exact (congrArg (E Y hY n) (iCycles_homogenizeCycle hY n y)).trans
        ((E Y hY n).apply_symm_apply _) |>.symm)
  refine (congrArg₂ (P.cup m n · ·) hx hy).trans ((P.cup_π m n _ _).trans ?_)
  symm
  apply continuousInhomogeneousCochainsHomologyIso_hom_homologyπ
  refine h.trans ?_
  rw [inhomCup_apply]
  exact congrArg (E Z hZ (m + n)) ((P.iCycles_cupCocycles m n _ _).trans
    (congrArg₂ (P.cupCochain m n · ·) (iCycles_homogenizeCycle hX m x)
      (iCycles_homogenizeCycle hY n y))).symm

end TauCeti.TopPairing
