module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Pow

/-! Stubs of units D3, P5, W3, G3, P7a, P7c, for the draft of P8b only. -/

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

/-! W3 -/

theorem existsUnique_perfectWittLatticeFunctor_map_eq_of_isVCover {κ : Type}
    [_root_.Finite κ] {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (Λ : ∀ k, (perfectWittLatticeFunctor p n).obj (B k))
    (h : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C), f k ≫ g₁ = f l ≫ g₂ →
      (perfectWittLatticeFunctor p n).map g₁ (Λ k) =
        (perfectWittLatticeFunctor p n).map g₂ (Λ l)) :
    ∃! Λ₀, ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ₀ = Λ k := sorry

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

/-- Not in Stmts83. Needed if the body of `HasAmpleModel` is not exposed. -/
theorem hasAmpleModel_iff {S : Set (Fin n → ℕ)} : HasAmpleModel.{u} p n S ↔
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : (wittTypeSubfunctor.{u} p n S).toFunctor ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (wittTypeι p n S)).obj (wittDetLine p n)) := Iff.rfl

/-! P7c -/

theorem exists_finite_family_separating {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) :
    ∃ m > 0, ∃ (N : ℕ) (s : Fin N → (schubertDetPow.{u} p n (insert μ S) m).sections),
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
        (∀ Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          ∃ i, PointModule.eval (s i) Λ ≠ 0) ∧
        ∀ Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          (∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
            _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') =
              PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') → Λ = Λ' := sorry

end TauCeti.AffineGrassmannian
