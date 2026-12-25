module
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections
open CategoryTheory Finset TauCeti TauCeti.AffineGrassmannian TauCeti.ProjectiveLattice
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
local notation "𝕎" => WittVector p
example (μ : Fin n → ℕ) {K : PerfAlg.{u} p} (Λ : WittLattice n K) : HasExactType μ Λ ↔
  (Λ ≤ standard _ _ _ ∧ Nonempty (RelQuotient (standard _ _ _) Λ ≃ₗ[𝕎 K.obj]
    ∀ j, 𝕎 K.obj ⧸ Ideal.span {(p : 𝕎 K.obj)} ^ μ j)) := hasExactType_iff
example (μ : Fin n → ℕ) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (c : (demazureResolution p n μ).obj K) (hc : HasExactType μ (c.val (univ.sup μ))) :
    ∃ v : ∀ i, (demazureGradedDet.{u} p μ i).sections,
      (∀ i, PointModule.eval (v i) c ≠ 0) ∧
      ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (c' : (demazureResolution p n μ).obj K'),
        ¬ HasExactType μ (c'.val (univ.sup μ)) →
          ∃ i < univ.sup μ, PointModule.eval (v i) c' = 0 := exists_section_demazureGradedDet hK c hc
example (μ : Fin n → ℕ) {K : PerfAlg.{u} p} (_ : IsField K.obj)
    {c c' : (demazureResolution p n μ).obj K}
    (h : c.val (univ.sup μ) = c'.val (univ.sup μ)) (hc : HasExactType μ (c.val (univ.sup μ))) :
    c = c' := eq_of_hasExactType h hc
#print axioms exists_section_demazureGradedDet
#print axioms eq_of_hasExactType
#print axioms hasExactType_iff_forall_span_eq_top
