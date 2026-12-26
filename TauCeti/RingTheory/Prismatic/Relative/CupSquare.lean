/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Relative.BocksteinCup
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Vanishing of cup squares of degree-one integral classes

At the prime two, applying the δ-operation to an integral one-cocycle gives an explicit
primitive for its cup square. At odd primes, graded commutativity suffices. Consequently
every degree-one Hodge–Tate class lifting integrally has vanishing square. This applies
in particular to Bocksteins of degree-zero classes.
-/

public noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Simplicial

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s)

/-- The three cofaces in the differential out of degree one. -/
abbrev edge (i : Fin 3) : (X.term 1).obj.D.prism.Hom (X.term 2).obj.D.prism :=
  hom (X.nerve.cosimplicial.δ (n := 1) i)

theorem d_one (x : (X.term 1).obj.D) :
    (X.complex.d 1 2).hom x = X.edge 0 x - X.edge 1 x + X.edge 2 x := by
  have h : X.complex.d 1 2 =
      X.algebra.modules.δ 0 - X.algebra.modules.δ 1 + X.algebra.modules.δ 2 := by
    erw [AlternatingCofaceMapComplex.obj_d_eq, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 by rfl, pow_zero, pow_one,
      neg_one_sq, one_zsmul, neg_one_zsmul, sub_eq_add_neg]
    rfl
  rw [h]
  rfl

theorem cupCochain_one (x y : (X.term 1).obj.D) :
    X.cupCochain 1 1 2 rfl x y = X.edge 2 x * X.edge 0 y := by
  have h₁ : SimplexCategory.subinterval 0 1 (by decide : 0 + 1 ≤ 2) = SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  have h₂ : SimplexCategory.subinterval 1 1 (by decide : 1 + 1 ≤ 2) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  unfold cupCochain
  erw [CosimplicialObject.mulPairing_cupBilin_apply, h₁, h₂]
  rfl

/-- For a one-cocycle, the additive correction term is a coboundary. -/
theorem d_delta_one (x : (X.term 1).obj.D) (hx : (X.complex.d 1 2).hom x = 0) :
    (X.complex.d 1 2).hom (DeltaRing.delta (A := (X.term 1).obj.D) p x) =
      -DeltaRing.addCorrection p (X.edge 2 x) (X.edge 0 x) := by
  have he : X.edge 1 x = X.edge 2 x + X.edge 0 x := by
    rw [d_one] at hx
    change X.edge 0 x - X.edge 1 x + X.edge 2 x = (0 : (X.term 2).obj.D) at hx
    apply eq_of_sub_eq_zero
    erw [show X.edge 1 x - (X.edge 2 x + X.edge 0 x) =
      -(X.edge 0 x - X.edge 1 x + X.edge 2 x) by abel, hx, neg_zero]
  rw [d_one, Hom.map_delta, Hom.map_delta, Hom.map_delta, he, DeltaRing.delta_add]
  abel

/-- At two, the δ-operation gives a primitive of the integral cup square. -/
theorem d_delta_eq_cup (hp : p = 2) (x : (X.term 1).obj.D)
    (hx : (X.complex.d 1 2).hom x = 0) :
    (X.complex.d 1 2).hom (DeltaRing.delta (A := (X.term 1).obj.D) p x) =
      X.cupCochain 1 1 2 rfl x x := by
  subst p
  rw [d_delta_one X x hx, cupCochain_one, DeltaRing.addCorrection_two, neg_neg]

/-- Every integral cohomology class in degree one has square zero, including at two. -/
theorem cup_self_one (a : X.complex.homology 1) : X.cup 1 1 2 rfl a a = 0 := by
  by_cases hp : p = 2
  · obtain ⟨z, rfl⟩ := X.complex.moduleCat_homologyπ_surjective 1 a
    unfold cup CosimplicialObject.cupProduct
    erw [TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ]
    apply (X.complex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
      (m := 1) (n := 2) (by simp) _).mpr
    refine ⟨DeltaRing.delta (A := (X.term 1).obj.D) p ((X.complex.iCycles 1).hom z), ?_⟩
    erw [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂]
    exact X.d_delta_eq_cup hp _ (X.complex.moduleCat_d_iCycles_apply 1 2 z)
  · have h : IsUnit (2 : A) := by
      simpa using TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson P.natCast_mem_jacobson
        ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
    have he : X.cup 1 1 2 rfl a a = -X.cup 1 1 2 rfl a a := by
      have hc := X.algebra.cupProduct_comm (n := 2) rfl a a
      simp only [mul_one, pow_one, neg_one_zsmul] at hc
      exact hc
    exact h.smul_eq_zero.mp ((two_smul A _).trans (eq_neg_iff_add_eq_zero.mp he))

/-- Reduced classes which lift to integral cohomology have vanishing cup square. -/
theorem reducedCup_reductionMap_self (a : X.complex.homology 1) :
    X.reducedCup 1 1 2 rfl ((homologyMap X.reductionMap 1).hom a)
      ((homologyMap X.reductionMap 1).hom a) = 0 := by
  rw [← reductionMap_cup, cup_self_one, map_zero]

/-- The cup square of the Bockstein of a degree-zero class vanishes. -/
theorem reducedCup_bockstein_self (d : P.Orientation) (a : X.reducedComplex.homology 0) :
    X.reducedCup 1 1 2 rfl ((X.bockstein d 0).hom a) ((X.bockstein d 0).hom a) = 0 :=
  X.reducedCup_reductionMap_self ((X.connecting d 0).hom a)

end TauCeti.Prism.Relative.CechDiagram
