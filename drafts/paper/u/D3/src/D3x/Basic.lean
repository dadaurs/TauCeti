/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import D3x.Chain
public import D3x.CanonicalEquiv
public import D3x.Effective
import D3x.Sigma
import D3x.StubR2
import TauCeti.RingTheory.Perfect.PointModule.HomGluing

/-!
# TODO
-/

public section

open CategoryTheory Finset TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => _root_.WittVector p

/-! ### The disjoint union of the Demazure resolutions -/

/-- The disjoint union of the Demazure resolutions of all types. -/
private noncomputable abbrev resolutions (p : ℕ) [Fact p.Prime] (n : ℕ) : PerfAlg.{u} p ⥤ Type u :=
  PointModule.sigmaFunctor fun μ : Fin n → ℕ ↦ demazureResolution p n μ

/-- The last lattice of a chain, on the disjoint union of the Demazure resolutions. -/
private noncomputable def resolutionsToEffective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    resolutions.{u} p n ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor where
  app A := ↾fun y ↦ (demazureResolutionToEffective y.1).app A y.2
  naturality A B f := by
    ext y
    exact (demazureResolutionToEffective y.1).naturality_apply f y.2

/-- The determinant lines of the chains, on the disjoint union of the Demazure resolutions. -/
private noncomputable def resolutionsLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (resolutions.{u} p n) :=
  PointModule.sigma fun μ ↦ demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)

section Line

variable {Λ : WittLattice n A} (y : (resolutions p n).obj A) (h : y.2.val (univ.sup y.1) = Λ)

/-- The value of the line at a chain. -/
private noncomputable def valueEquiv : (resolutionsLine p n).value y ≃ₗ[A.obj]
    (demazureDetPow p y.1 (fun _ ↦ 1) (univ.sup y.1)).value y.2 :=
  PointModule.sigmaValueEquiv (fun μ : Fin n → ℕ ↦ demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)) y
#check 1
/-- The value of the line at a chain `y` with last lattice `Λ` is the determinant line of the
filtration of `W(A)ⁿ ⧸ Λ` given by `y`. -/
private noncomputable def lineEquiv : (resolutionsLine p n).value y ≃ₛₗ[A.toQuotientSpan]
    (chainFiltration y.2 h).detLine :=
  let e := chainDetLineEquiv y.2 h (univ.sup y.1)
  (valueEquiv y).trans e

end Line

end TauCeti.AffineGrassmannian
