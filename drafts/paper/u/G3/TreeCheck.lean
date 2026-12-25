import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Projective
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Truncation
import TauCeti.Algebra.Module.LinearMap.Semilinear.Surjective
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Snoc
import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
open CategoryTheory AlgebraicGeometry Finset TauCeti.AlgebraicGeometry TauCeti AffineGrassmannian
universe u
example (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
      (P : ℕ → InvertibleSheaf (X.perfection p hX)) (a : ℕ → ℕ),
      (∀ i, 0 < a i) ∧
      (∀ i, Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj (P i).obj) ≅
        demazureGradedDet p μ i)) ∧
      (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (P i) ^ a i).IsAmple :=
  exists_isProjectiveOver_iso_demazureResolution p μ
#print axioms exists_isProjectiveOver_iso_demazureResolution
#print axioms exists_isUniversalQuotient_demazureGraded
#print axioms nonempty_pullback_demazureGradedDet_iso
#print axioms LinearMap.exists_linearEquiv_apply_eq_of_ker_eq
#print axioms ProjectiveLattice.IsDemazureChain.snoc
#lint in TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution
#lint in TauCeti.Algebra.Module.LinearMap.Semilinear
#lint in TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain
