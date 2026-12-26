/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Prismatic.Relative.BocksteinCup
public import TauCeti.RingTheory.Prismatic.Relative.StructureMap

/-!
# The Hodge–Tate map on differentials

The oriented Bockstein of the structure map is a derivation over the reduction of the
base prism. Its universal factorization is the degree-one Hodge–Tate map on ordinary
Kähler differentials. We also record its behavior under changes of orientation.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s) (d : P.Orientation)
  [Algebra (A ⧸ P.ideal) R] [IsScalarTower A (A ⧸ P.ideal) R]

/-- The action of the reduced base on cohomology, through the affine algebra. -/
local instance (n : ℕ) : Module (A ⧸ P.ideal) (X.reducedCohomology n) :=
  Module.compHom _ (algebraMap (A ⧸ P.ideal) R)

local instance (n : ℕ) : IsScalarTower (A ⧸ P.ideal) R (X.reducedCohomology n) :=
  IsScalarTower.of_compHom _ _ _

/-- The Bockstein applied to affine functions. -/
@[expose] def etaDerivation : Derivation (A ⧸ P.ideal) R (X.reducedCohomology 1) :=
  Derivation.mk'
    { toFun := fun r ↦ (X.bockstein d 0).hom (X.scalarClass r)
      map_add' := fun r t ↦ by rw [map_add, map_add]; rfl
      map_smul' := fun a r ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        change (X.bockstein d 0).hom (X.scalarClass (algebraMap A (A ⧸ P.ideal) b • r)) =
          algebraMap (A ⧸ P.ideal) R (algebraMap A (A ⧸ P.ideal) b) •
            (show X.reducedCohomology 1 from (X.bockstein d 0).hom (X.scalarClass r))
        rw [IsScalarTower.algebraMap_smul, ← IsScalarTower.algebraMap_apply,
          algebraMap_smul_reducedCohomology, map_smul, map_smul] }
    (fun r t ↦ by
      change (X.bockstein d 0).hom (X.scalarClass (r * t)) = _
      rw [scalarClass_mul, bockstein_reducedCup, pow_zero, one_smul, reducedCup_scalarClass]
      exact add_comm _ _)

/-- The degree-one Hodge–Tate map on ordinary Kähler differentials. -/
@[expose] def etaOne : KaehlerDifferential (A ⧸ P.ideal) R →ₗ[R] X.reducedCohomology 1 :=
  (X.etaDerivation d).liftKaehlerDifferential

theorem etaOne_D (r : R) :
    X.etaOne d (KaehlerDifferential.D (A ⧸ P.ideal) R r) =
      (X.bockstein d 0).hom (X.scalarClass r) :=
  (X.etaDerivation d).liftKaehlerDifferential_comp_D r

/-- The oriented degree-one comparison transforms with inverse weight one. -/
theorem etaOne_change (e : P.Orientation) {a : A} (ha : a * d.gen = e.gen) :
    algebraMap A R a • X.etaOne e = X.etaOne d := by
  apply Derivation.liftKaehlerDifferential_unique
  ext r
  change algebraMap A R a • X.etaOne e (KaehlerDifferential.D (A ⧸ P.ideal) R r) =
    X.etaOne d (KaehlerDifferential.D (A ⧸ P.ideal) R r)
  rw [algebraMap_smul_reducedCohomology, etaOne_D, etaOne_D]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.bockstein_change d e ha 0))
    (X.scalarClass r)

/-- Exact forms map to Bockstein cocycles. -/
theorem bockstein_etaOne_D (r : R) :
    (X.bockstein d 1).hom (X.etaOne d (KaehlerDifferential.D (A ⧸ P.ideal) R r)) = 0 := by
  rw [etaOne_D]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.bockstein_sq d 0)) (X.scalarClass r)

end TauCeti.Prism.Relative.CechDiagram
