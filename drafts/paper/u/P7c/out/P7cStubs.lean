module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.AugmentedBaseLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.RingTheory.Perfect.PointModule.Pow

/-! Stubs of units D3, P5, G3, P7a, P7b, for the draft of P7c only. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TensorProduct Finset MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-! D3 -/

noncomputable def effectiveWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | (show WittLattice n A from Λ) ≤ standard _ _ _}
  map := sorry

theorem wittTypeSubfunctor_le_effective (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n S ≤ effectiveWittLatticeSubfunctor p n := sorry

noncomputable def wittDetLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (effectiveWittLatticeSubfunctor.{u} p n).toFunctor := sorry

theorem isVectorBundle_wittDetLine : (wittDetLine.{u} p n).IsVectorBundle 1 := sorry

/-! P5 -/

noncomputable abbrev wittTypeι (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    (wittTypeSubfunctor.{u} p n S).toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)

noncomputable abbrev schubertDetPow (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) (m : ℕ) :
    PointModule (wittTypeSubfunctor.{u} p n S).toFunctor :=
  (PointModule.pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)

/-! G3 -/

theorem exists_projective_model_demazureResolution (p : ℕ) [Fact p.Prime] (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
      (P : ℕ → InvertibleSheaf (X.perfection p hX)) (a : ℕ → ℕ),
      (∀ i, 0 < a i) ∧
      (∀ i, Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj (P i).obj) ≅
        demazureGradedDet p μ i)) ∧
      (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (P i) ^ a i).IsAmple := sorry

/-! P7a -/

def HasAmpleModel (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) : Prop :=
  ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
    (hX : (p : Γ(X, ⊤)) = 0)
    (e : (wittTypeSubfunctor.{u} p n S).toFunctor ≅ perfectPoints p (X.perfection p hX))
    (L : InvertibleSheaf (X.perfection p hX)),
    (LineBundleClass.mk L).IsAmple ∧
      Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
        (PointModule.pullback (wittTypeι p n S)).obj (wittDetLine p n))

/-! P7b -/

theorem exists_section_ne_zero {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) :
    ∃ m > 0, ∃ s : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 := sorry

theorem exists_sections_separating {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 ∧
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := sorry

end TauCeti.AffineGrassmannian
