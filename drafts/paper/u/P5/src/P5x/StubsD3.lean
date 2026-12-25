/-
Stubs of unit D3 (statements of Stmts83.lean, section D3, over the committed definitions), and
`wittTypeι`, `schubertDetPow`, which the referee moved to D3. To be replaced by the import of D3's
file on the determinant line.
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Pow
public import Mathlib.CategoryTheory.Subfunctor.Image

public section

open CategoryTheory

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The lattices contained in the standard lattice. -/
noncomputable def effectiveWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | (show WittLattice n A from Λ) ≤ standard _ _ _}
  map := sorry

theorem wittTypeSubfunctor_le_effective (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n S ≤ effectiveWittLatticeSubfunctor p n := sorry

/-- The line `det (W(A)ⁿ ⧸ Λ)`, natural in `Λ`. -/
noncomputable def wittDetLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (effectiveWittLatticeSubfunctor.{u} p n).toFunctor := sorry

theorem isVectorBundle_wittDetLine : (wittDetLine.{u} p n).IsVectorBundle 1 := sorry

/-- The end of a chain, as an effective lattice. -/
noncomputable def demazureResolutionToEffective (μ : Fin n → ℕ) :
    demazureResolution.{u} p n μ ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.lift (demazureResolutionEnd μ) sorry

/-- NOT in Stmts83 (there it is the definition of `demazureResolutionToEffective`). -/
theorem demazureResolutionToEffective_ι (μ : Fin n → ℕ) :
    demazureResolutionToEffective.{u} (p := p) μ ≫ Subfunctor.ι _ = demazureResolutionEnd μ :=
  Subfunctor.lift_ι _ _

/-- The inclusion of a finite union of Schubert bounds into the effective lattices. -/
noncomputable abbrev wittTypeι (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    (wittTypeSubfunctor.{u} p n S).toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)

/-- The `m`-th power of the determinant line on a finite union of Schubert bounds. -/
noncomputable abbrev schubertDetPow (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) (m : ℕ) :
    PointModule (wittTypeSubfunctor.{u} p n S).toFunctor :=
  (PointModule.pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)

end TauCeti.AffineGrassmannian
