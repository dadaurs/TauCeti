/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.Prismatic.Relative.BocksteinCup

/-!
# The graded Hodge–Tate algebra

The direct sum of reduced Čech cohomology groups is a graded algebra over the
reduction of the base prism. Multiplication of homogeneous elements is the cup product.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped DirectSum

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s)

/-- The family of homogeneous components with the reduced base action. -/
abbrev components (n : ℕ) := ↥(X.hodgeTate n)

/-- Biadditive multiplication on the homogeneous components. -/
@[expose] def gradedCup (i j : ℕ) : X.components i →+ X.components j →+ X.components (i + j) :=
  let f := LinearMap.toAddMonoidHom'.comp (X.reducedCup i j (i + j) rfl).toAddMonoidHom
  f

theorem mk_gradedCup {i j n : ℕ} (h : i + j = n) (a : X.components i) (b : X.components j) :
    GradedMonoid.mk (A := X.components) (i + j) (X.gradedCup i j a b) =
      GradedMonoid.mk n (X.reducedCup i j n h a b) := by
  subst n
  rfl

instance : _root_.DirectSum.GRing X.components :=
  TauCeti.DirectSum.gRingOfMul X.gradedCup X.reducedUnit
    (fun {i} a ↦ by
      erw [mk_gradedCup X (zero_add i)]
      exact congrArg (GradedMonoid.mk (A := X.components) i) (X.reducedUnit_left i a))
    (fun {i} a ↦ congrArg (GradedMonoid.mk (A := X.components) i) (X.reducedUnit_right i a))
    (fun {i j k} a b c ↦ by
      erw [mk_gradedCup X (add_assoc i j k)]
      exact congrArg (GradedMonoid.mk (A := X.components) (i + (j + k)))
        (X.reducedCup_assoc rfl (add_assoc i j k) rfl rfl a b c))

/-- The total Hodge–Tate cohomology ring. -/
abbrev total := ⨁ i, X.components i

/-- Inclusion of a homogeneous class in the total ring. -/
abbrev incl (i : ℕ) : X.components i →+ X.total := _root_.DirectSum.of X.components i

theorem incl_mul {i j n : ℕ} (h : i + j = n) (a : X.components i) (b : X.components j) :
    X.incl i a * X.incl j b = X.incl n (X.reducedCup i j n h a b) := by
  subst n
  exact _root_.DirectSum.of_mul_of a b

theorem incl_unit : X.incl 0 X.reducedUnit = 1 := rfl

/-- The reduced base acts through multiples of the unit. -/
@[expose] def baseClass : (A ⧸ P.ideal) →+ X.components 0 :=
  (LinearMap.toSpanSingleton (A ⧸ P.ideal) (X.components 0) X.reducedUnit).toAddMonoidHom

theorem baseClass_mk (a : A) :
    X.baseClass (Ideal.Quotient.mk P.ideal a) = a • X.reducedUnit := rfl

theorem mk_baseClass_mul {i : ℕ} (r : A ⧸ P.ideal) (x : X.components i) :
    GradedMonoid.mk (A := X.components) 0 (X.baseClass r) * GradedMonoid.mk i x =
      GradedMonoid.mk i (r • x) := by
  refine (X.mk_gradedCup (zero_add i) (X.baseClass r) x).trans ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change X.reducedComplex.homology i at x
  erw [baseClass_mk, map_smul, LinearMap.smul_apply, reducedUnit_left]
  rfl

theorem mk_mul_baseClass {i : ℕ} (r : A ⧸ P.ideal) (x : X.components i) :
    GradedMonoid.mk (A := X.components) i x * GradedMonoid.mk 0 (X.baseClass r) =
      GradedMonoid.mk i (r • x) := by
  refine (X.mk_gradedCup (add_zero i) x (X.baseClass r)).trans ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change X.reducedComplex.homology i at x
  erw [baseClass_mk, map_smul, reducedUnit_right]
  rfl

instance : _root_.DirectSum.GAlgebra (A ⧸ P.ideal) X.components where
  toFun := X.baseClass
  map_one := one_smul (A ⧸ P.ideal) (show X.components 0 from X.reducedUnit)
  map_mul r s := by
    refine Eq.trans ?_ (X.mk_baseClass_mul r (X.baseClass s)).symm
    exact congrArg (GradedMonoid.mk (A := X.components) 0)
      (mul_smul r s (show X.components 0 from X.reducedUnit))
  commutes r := fun ⟨_, x⟩ ↦ (X.mk_baseClass_mul r x).trans (X.mk_mul_baseClass r x).symm
  smul_def r := fun ⟨_, x⟩ ↦ (X.mk_baseClass_mul r x).symm

theorem algebraMap_total (r : A ⧸ P.ideal) :
    algebraMap (A ⧸ P.ideal) X.total r = X.incl 0 (X.baseClass r) := rfl

end TauCeti.Prism.Relative.CechDiagram
