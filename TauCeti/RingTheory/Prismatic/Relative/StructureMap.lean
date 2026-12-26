/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.AlgebraZero
public import TauCeti.RingTheory.Prismatic.Relative.Cup

/-!
# The affine structure map and scalar action on Hodge–Tate cohomology

The maps from the affine ring to the reductions of the terms give a homomorphism into
degree-zero cohomology. Cup product with its image makes every reduced cohomology group
a module over the affine ring.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped Simplicial

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s)

/-- The structure map into zeroth cohomology, in its equalizer model. -/
@[expose] def etaZero : R →ₐ[A] X.reducedAlgebra.algebraZero :=
  let f : R →ₐ[A] X.reducedAlgebra.obj ⦋0⦌ :=
    { (X.term 0).obj.siteMap with commutes' := (X.term 0).obj.comm }
  f.codRestrict X.reducedAlgebra.algebraZero fun r ↦
    (reductionPresheaf_map_siteMap (X.nerve.cosimplicial.δ 0) r).trans
      (reductionPresheaf_map_siteMap (X.nerve.cosimplicial.δ 1) r).symm

theorem etaZero_val (r : R) :
    (X.etaZero r).val = (X.term 0).obj.siteMap r := rfl

/-- The structure map into the cohomology of the reduced cochain complex. -/
@[expose] def scalarClass : R →ₗ[A] X.reducedComplex.homology 0 :=
  X.reducedAlgebra.algebraZeroEquiv.toLinearMap.comp X.etaZero.toLinearMap

theorem scalarClass_one : X.scalarClass 1 = X.reducedUnit := by
  change X.reducedAlgebra.algebraZeroEquiv (X.etaZero 1) = _
  rw [map_one]
  exact X.reducedAlgebra.algebraZeroEquiv_one

theorem scalarClass_mul (r t : R) :
    X.scalarClass (r * t) = X.reducedCup 0 0 0 rfl (X.scalarClass r) (X.scalarClass t) := by
  change X.reducedAlgebra.algebraZeroEquiv (X.etaZero (r * t)) = _
  rw [map_mul]
  exact X.reducedAlgebra.algebraZeroEquiv_mul _ _

/-- Reduced cohomology equipped with the affine scalar action. -/
@[expose] def reducedCohomology (n : ℕ) : Type u := X.reducedComplex.homology n

instance (n : ℕ) : AddCommGroup (X.reducedCohomology n) :=
  inferInstanceAs (AddCommGroup (X.reducedComplex.homology n))

/-- Multiplication by the classes of affine functions as endomorphisms. -/
@[expose] def scalarEnd (n : ℕ) : R →+* Module.End A (X.reducedComplex.homology n) where
  toFun r := X.reducedCup 0 n n (zero_add n) (X.scalarClass r)
  map_add' r t := by rw [map_add, map_add]
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by
    rw [scalarClass_one]
    exact LinearMap.ext (X.reducedUnit_left n)
  map_mul' r t := by
    rw [scalarClass_mul]
    exact LinearMap.ext fun x ↦ X.reducedCup_assoc rfl (zero_add n) (zero_add n) (zero_add n)
      (X.scalarClass r) (X.scalarClass t) x

instance (n : ℕ) : Module R (X.reducedCohomology n) :=
  Module.compHom (X.reducedComplex.homology n) (X.scalarEnd n)

theorem smul_reducedCohomology {n : ℕ} (r : R) (x : X.reducedCohomology n) :
    r • x = X.reducedCup 0 n n (zero_add n) (X.scalarClass r) x := rfl

theorem algebraMap_smul_reducedCohomology {n : ℕ} (a : A) (x : X.reducedCohomology n) :
    algebraMap A R a • x = a • (show X.reducedComplex.homology n from x) := by
  rw [smul_reducedCohomology, Algebra.algebraMap_eq_smul_one, map_smul, scalarClass_one,
    map_smul]
  exact congrArg (a • ·) (X.reducedUnit_left n x)

theorem reducedCup_scalarClass {n : ℕ} (r : R) (x : X.reducedComplex.homology n) :
    X.reducedCup n 0 n (add_zero n) x (X.scalarClass r) =
      X.reducedCup 0 n n (zero_add n) (X.scalarClass r) x := by
  simpa using X.reducedCup_comm (zero_add n) (X.scalarClass r) x

theorem reducedCup_smul_left {i j n : ℕ} (h : i + j = n) (r : R)
    (x : X.reducedCohomology i) (y : X.reducedCohomology j) :
    X.reducedCup i j n h (r • x) y =
      r • (show X.reducedCohomology n from X.reducedCup i j n h x y) :=
  X.reducedCup_assoc (zero_add i) h h (zero_add n) (X.scalarClass r) x y

theorem reducedCup_smul_right {i j n : ℕ} (h : i + j = n) (r : R)
    (x : X.reducedCohomology i) (y : X.reducedCohomology j) :
    X.reducedCup i j n h x (r • y) =
      r • (show X.reducedCohomology n from X.reducedCup i j n h x y) := by
  refine (X.reducedCup_assoc (add_zero i) h (zero_add j) h x (X.scalarClass r) y).symm.trans ?_
  erw [reducedCup_scalarClass]
  exact X.reducedCup_smul_left h r x y

/-- The reduced cup product is bilinear over the affine ring. -/
@[expose] def cupR (i j n : ℕ) (h : i + j = n) :
    X.reducedCohomology i →ₗ[R] X.reducedCohomology j →ₗ[R] X.reducedCohomology n :=
  LinearMap.mk₂ R (fun x y ↦ X.reducedCup i j n h x y)
    (fun x x' y ↦ LinearMap.congr_fun (map_add (X.reducedCup i j n h) x x') y)
    (X.reducedCup_smul_left h) (fun x ↦ map_add (X.reducedCup i j n h x))
    (X.reducedCup_smul_right h)

theorem cupR_apply {i j n : ℕ} (h : i + j = n) (x : X.reducedCohomology i)
    (y : X.reducedCohomology j) : X.cupR i j n h x y = X.reducedCup i j n h x y := rfl

end TauCeti.Prism.Relative.CechDiagram
