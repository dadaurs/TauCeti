/-
Stubs of units D3 (`demazureDetPow`, `nonempty_pullback_wittDetLine_iso`), G3 and P6b, with the
statements of Stmts83.lean over the committed definitions.
-/
module

public import P5x.StubsD3
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.AugmentedBaseLocus

public section

open CategoryTheory AlgebraicGeometry TensorProduct Finset

universe u

namespace TauCeti

open TauCeti.AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]

/-- P6b -/
theorem exists_section_ne_zero_of_isAmple {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (x : (perfectPoints p Y).obj K) :
    ∃ m > 0, ∃ s : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      PointModule.eval s x ≠ 0 := sorry

/-- P6b -/
theorem exists_sections_separating_of_isAmple {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x y : (perfectPoints p Y).obj K} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[K.obj] PointModule.eval t y :
        _ ⊗[K.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[K.obj] PointModule.eval s y := sorry

namespace AffineGrassmannian

open MonoidalCategory

variable {n : ℕ}

/-- D3 -/
noncomputable def demazureDetPow (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (a : ℕ → ℕ) :
    ℕ → PointModule (demazureResolution.{u} p n μ)
  | 0 => 𝟙_ _
  | h + 1 => demazureDetPow p μ a h ⊗ tensorPow (demazureGradedDet p μ h) (a h)

/-- D3 (not in Stmts83; in the draft of D3) -/
theorem demazureDetPow_zero (μ : Fin n → ℕ) (a : ℕ → ℕ) :
    demazureDetPow.{u} p μ a 0 = 𝟙_ (PointModule (demazureResolution.{u} p n μ)) := (rfl)

/-- D3 (not in Stmts83; in the draft of D3) -/
theorem demazureDetPow_succ (μ : Fin n → ℕ) (a : ℕ → ℕ) (h : ℕ) :
    demazureDetPow.{u} p μ a (h + 1) =
      demazureDetPow p μ a h ⊗ tensorPow (demazureGradedDet p μ h) (a h) := (rfl)

/-- D3 -/
theorem nonempty_pullback_wittDetLine_iso (μ : Fin n → ℕ) :
    Nonempty ((PointModule.pullback (demazureResolutionToEffective μ)).obj (wittDetLine.{u} p n) ≅
      demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)) := sorry

/-- G3 -/
theorem exists_projective_model_demazureResolution (p : ℕ) [Fact p.Prime] (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
      (P : ℕ → InvertibleSheaf (X.perfection p hX)) (a : ℕ → ℕ),
      (∀ i, 0 < a i) ∧
      (∀ i, Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj (P i).obj) ≅
        demazureGradedDet p μ i)) ∧
      (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (P i) ^ a i).IsAmple := sorry

end AffineGrassmannian

end TauCeti
