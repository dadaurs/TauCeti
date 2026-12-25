import P8b.Step

/-! The statement of `Stmts83.lean` for P8b, the axioms, and the linters. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

example {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) :
    HasAmpleModel.{u} p n (insert μ S) := .insert hS hmod hμ hμS

end TauCeti.AffineGrassmannian

#print axioms AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi
#print axioms AlgebraicGeometry.IsVSurjective.hom_ext_of_isReduced
#print axioms AlgebraicGeometry.IsVSurjective.exists_isVCover_comp_eq
