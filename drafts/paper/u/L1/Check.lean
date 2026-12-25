module
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.BaseChange
/-! The statements of Stmts83, section L1, from the committed ones (`IsModification` etc. there are
the ones for `p`). -/
open CategoryTheory TensorProduct Finset TauCeti TauCeti.AffineGrassmannian TauCeti.ProjectiveLattice
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
local notation "𝕎" => WittVector p

theorem map' {A B : PerfAlg.{u} p} (f : A ⟶ B) {r : ℕ}
    {Λ Λ' : WittLattice n A} (h : IsModification (p : 𝕎 A.obj) r Λ Λ') :
    IsModification (p : 𝕎 B.obj) r (show WittLattice n B from (perfectWittLatticeFunctor p n).map f Λ)
      ((perfectWittLatticeFunctor p n).map f Λ') := h.awayNatCastBaseChange _ (map_natCast _ p)

noncomputable def equiv' (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    {Λ₀ Λ : WittLattice n A} (h : Λ ≤ Λ₀) :
    {c : ℕ → WittLattice n A //
      c 0 = Λ₀ ∧ IsDemazureChain (p : 𝕎 A.obj) μ c ∧ c (univ.sup μ) = Λ} ≃
        (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ (RelQuotient Λ₀ Λ) :=
  demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ h

example (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    {Λ₀ Λ : WittLattice n A} (h : Λ ≤ Λ₀)
    (c : {c : ℕ → WittLattice n A //
      c 0 = Λ₀ ∧ IsDemazureChain (p : 𝕎 A.obj) μ c ∧ c (univ.sup μ) = Λ}) (i : ℕ)
      (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ (equiv' μ h c).N i ↔
      (x : Fin n → _) ∈ c.val i := by simp [equiv']

example (μ : Fin n → ℕ) {A B : PerfAlg.{u} p} (f : A ⟶ B)
    [Algebra (𝕎 A.obj) (𝕎 B.obj)] {Λ₀ Λ : WittLattice n A}
    {Λ₀' Λ' : WittLattice n B} (h : Λ ≤ Λ₀) (h' : Λ' ≤ Λ₀')
    (e : 𝕎 B.obj ⊗[𝕎 A.obj] RelQuotient Λ₀ Λ ≃ₗ[𝕎 B.obj] RelQuotient Λ₀' Λ')
    (he : IsRelQuotientBaseChange (WittVector.map f.hom.hom) e)
    (c : {c : ℕ → WittLattice n A // c 0 = Λ₀ ∧ IsDemazureChain (p : 𝕎 A.obj) μ c ∧
      c (univ.sup μ) = Λ})
    (c' : {c : ℕ → WittLattice n B // c 0 = Λ₀' ∧ IsDemazureChain (p : 𝕎 B.obj) μ c ∧
      c (univ.sup μ) = Λ'})
    (hc : ∀ i, (perfectWittLatticeFunctor p n).map f (c.val i) = c'.val i) (i : ℕ) :
    (((equiv' μ h c).N i).baseChange (𝕎 B.obj)).map e.toLinearMap = (equiv' μ h' c').N i :=
  map_baseChange_demazureChainEquiv_N _ _ h h' he c c' hc i

example (μ : Fin n → ℕ) {A : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj A) :
    (demazureResolutionEnd μ).app A c = c.val (univ.sup μ) := by simp

-- a chain over a further ring, in the form used for local existence
example (μ : Fin n → ℕ) {A B : PerfAlg.{u} p} (f : A ⟶ B) (c : ℕ → WittLattice n A)
    (hc : IsDemazureChain (p : 𝕎 A.obj) μ c) :
    IsDemazureChain (p : 𝕎 B.obj) μ
      fun i ↦ show WittLattice n B from (perfectWittLatticeFunctor p n).map f (c i) :=
  hc.awayNatCastBaseChange _ (map_natCast _ p)

example {A B : PerfAlg.{u} p} (f : A ⟶ B) [Algebra (𝕎 A.obj) (𝕎 B.obj)]
    (halg : algebraMap (𝕎 A.obj) (𝕎 B.obj) = WittVector.map f.hom.hom)
    {Λ₀ Λ : WittLattice n A} {Λ₀' Λ' : WittLattice n B} (h : Λ ≤ Λ₀)
    (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h₁ : (perfectWittLatticeFunctor p n).map f Λ = Λ') :
    ∃ e : 𝕎 B.obj ⊗[𝕎 A.obj] RelQuotient Λ₀ Λ ≃ₗ[𝕎 B.obj] RelQuotient Λ₀' Λ',
      IsRelQuotientBaseChange (WittVector.map f.hom.hom) e :=
  exists_isRelQuotientBaseChange halg h h₀ h₁

example (μ : Fin n → ℕ) {A : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj A) :
    (demazureResolutionEnd μ).app A c ∈ (wittTypeSubfunctor p n {μ}).obj A :=
  demazureResolutionEnd_mem c
