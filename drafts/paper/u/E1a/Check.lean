import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
open TauCeti TauCeti.AffineGrassmannian TauCeti.ProjectiveLattice CategoryTheory Finset
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
-- the statement of Stmts83
theorem old {S : Finset (Fin n → ℕ)} {A : PerfAlg.{u} p}
    {Λ₀ Λ : WittLattice n A} (_hle : Λ ≤ Λ₀)
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), ∃ μ ∈ S,
      ∃ c : ℕ → WittLattice n K, c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ ∧
        IsDemazureChain (p : WittVector p K.obj) μ c ∧ c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) :
    ∃ (B : S → PerfAlg.{u} p) (f : ∀ μ, A ⟶ B μ),
      (RingHom.pi fun μ ↦ (f μ).hom.hom).IsVCover ∧
        ∀ μ : S, ∃ c : ℕ → WittLattice n (B μ),
          c 0 = (perfectWittLatticeFunctor p n).map (f μ) Λ₀ ∧ IsDemazureChain (p : WittVector p (B μ).obj) μ.val c ∧
            c (univ.sup μ.val) = (perfectWittLatticeFunctor p n).map (f μ) Λ :=
  exists_isVCover_and_isDemazureChain (S := (S : Set (Fin n → ℕ))) h
#lint in TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
#print axioms exists_isVCover_and_isDemazureChain
#print axioms exists_isVCover_and_demazureResolutionEnd_eq
#print axioms mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq
