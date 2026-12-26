/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Relative.DeRham
public import TauCeti.RingTheory.Prismatic.Relative.Differentials

/-!
# The degreewise Hodge–Tate morphisms on exterior powers

Restrict the differential graded comparison to the homogeneous components of the
de Rham algebra. These maps are linear over the affine algebra, preserve exterior
products and commute with the differentials.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s) (d : P.Orientation)
/-- Inclusion of a reduced cohomology group with its affine scalar action. -/
abbrev inclR (n : ℕ) : X.reducedCohomology n →+ X.total := X.incl n

theorem inclR_injective (n : ℕ) : Function.Injective (X.inclR n) :=
  _root_.DirectSum.of_injective (β := X.components) n

theorem inclR_cupR {i j n : ℕ} (h : i + j = n)
    (x : X.reducedCohomology i) (y : X.reducedCohomology j) :
    X.inclR n (X.cupR i j n h x y) = X.inclR i x * X.inclR j y :=
  (X.incl_mul h x y).symm

/-- The homogeneous projection from the total ring to one cohomology group. -/
abbrev project (n : ℕ) : X.total →+ X.reducedCohomology n :=
  (_root_.DirectSum.component (A ⧸ P.ideal) ℕ X.components n).toAddMonoidHom

theorem inclR_project {n : ℕ} {x : X.total} (hx : x ∈ X.grading n) :
    X.inclR n (X.project n x) = x := by
  obtain ⟨a, rfl⟩ := X.mem_grading_iff.mp hx
  exact congrArg (X.incl n) (_root_.DirectSum.component.lof_self
    (A ⧸ P.ideal) n a)

variable [Algebra (A ⧸ P.ideal) R] [IsScalarTower A (A ⧸ P.ideal) R]

theorem inclR_smul {n : ℕ} (r : R) (x : X.reducedCohomology n) :
    X.inclR n (r • x) = X.etaAlgebra r * X.inclR n x :=
  (X.incl_mul (zero_add n) (X.scalarClass r) x).symm

theorem eta_mem_grading {n : ℕ} (ω : ⋀[R]^n Ω[R⁄(A ⧸ P.ideal)]) :
    X.eta d ω.val ∈ X.grading n :=
  (X.eta d).toGradedAlgHom.map_mem
    (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mpr ω.property)

/-- The oriented Hodge–Tate morphism in degree n on algebraic differential forms. -/
@[expose] def etaForm (n : ℕ) : (⋀[R]^n Ω[R⁄(A ⧸ P.ideal)]) →ₗ[R] X.reducedCohomology n where
  toFun ω := X.project n (X.eta d ω.val)
  map_add' ω τ := by rw [Submodule.coe_add, map_add, map_add]
  map_smul' r ω := by
    apply X.inclR_injective n
    rw [RingHom.id_apply, inclR_project X (X.eta_mem_grading d (r • ω)),
      inclR_smul, inclR_project X (X.eta_mem_grading d ω), Submodule.coe_smul_of_tower,
      Algebra.smul_def, map_mul, eta_algebraMap]

theorem inclR_etaForm {n : ℕ} (ω : ⋀[R]^n Ω[R⁄(A ⧸ P.ideal)]) :
    X.inclR n (X.etaForm d n ω) = X.eta d ω.val :=
  X.inclR_project (X.eta_mem_grading d ω)

/-- Wedge products map to cup products. -/
theorem etaForm_mul {i j : ℕ} (ω : ⋀[R]^i Ω[R⁄(A ⧸ P.ideal)])
    (τ : ⋀[R]^j Ω[R⁄(A ⧸ P.ideal)]) :
    X.etaForm d (i + j) ⟨ω.val * τ.val, SetLike.mul_mem_graded ω.property τ.property⟩ =
      X.cupR i j (i + j) rfl (X.etaForm d i ω) (X.etaForm d j τ) := by
  apply X.inclR_injective
  rw [inclR_etaForm, inclR_cupR, inclR_etaForm, inclR_etaForm]
  exact map_mul (X.eta d) _ _

/-- The comparison intertwines exterior differentiation and the Bockstein. -/
theorem etaForm_extDeriv {n : ℕ} (ω : ⋀[R]^n Ω[R⁄(A ⧸ P.ideal)]) :
    X.etaForm d (n + 1) ⟨KaehlerDeRham.extDeriv (A ⧸ P.ideal) R ω.val,
      KaehlerDeRham.extDeriv_mem_exteriorPower ω.property⟩ =
      (X.bockstein d n).hom (X.etaForm d n ω) := by
  apply X.inclR_injective
  rw [inclR_etaForm]
  exact ((X.eta d).map_d ω.val).symm.trans
    ((congrArg (X.totalBeta d) (X.inclR_etaForm d ω).symm).trans (X.totalBeta_incl d _))

/-- A one-form as an element of the first exterior power. -/
@[expose] def formOne :
    Ω[R⁄(A ⧸ P.ideal)] →ₗ[R] (⋀[R]^1 Ω[R⁄(A ⧸ P.ideal)]) :=
  (_root_.ExteriorAlgebra.ι R).codRestrict _ fun x ↦ by
    rw [_root_.ExteriorAlgebra.exteriorPower, pow_one]
    exact ⟨x, rfl⟩

/-- The degree-one comparison recovers the map defined by the universal derivation. -/
theorem etaForm_one :
    (X.etaForm d 1).comp (formOne (P := P) (R := R)) = X.etaOne d := by
  apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation (A ⧸ P.ideal) R)
  intro r
  refine Eq.trans ?_ (X.etaOne_D d r).symm
  apply X.inclR_injective 1
  rw [LinearMap.comp_apply, inclR_etaForm]
  exact X.eta_ι_D d r

end TauCeti.Prism.Relative.CechDiagram
