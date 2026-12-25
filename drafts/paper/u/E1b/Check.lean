module
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.NaturalFunction
open CategoryTheory Finset TauCeti TauCeti.AffineGrassmannian TauCeti.ProjectiveLattice
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
local notation "𝕎" => WittVector p
theorem natural_function_on_chains_eq {K : PerfAlg.{u} p} (_hK : IsField K.obj) (μ : Fin n → ℕ)
    (Λ₀ Λ : WittLattice n K)
    (s : ∀ (T : PerfAlg.{u} p) (_ : K ⟶ T), (ℕ → WittLattice n T) → T.obj)
    (hs : ∀ (T T' : PerfAlg.{u} p) (φ : K ⟶ T) (g : T ⟶ T') (c : ℕ → WittLattice n T),
      c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ → IsDemazureChain (p : 𝕎 T.obj) μ c →
      c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ →
        s T' (φ ≫ g) (fun i ↦ (perfectWittLatticeFunctor p n).map g (c i)) = g.hom.hom (s T φ c))
    {T : PerfAlg.{u} p} (φ : K ⟶ T) (c c' : ℕ → WittLattice n T)
    (h₀ : c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀) (hc : IsDemazureChain (p : 𝕎 T.obj) μ c)
    (h₁ : c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ)
    (h₀' : c' 0 = (perfectWittLatticeFunctor p n).map φ Λ₀) (hc' : IsDemazureChain (p : 𝕎 T.obj) μ c')
    (h₁' : c' (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) :
    s T φ c = s T φ c' := apply_eq_of_isDemazureChain hs φ h₀ hc h₁ h₀' hc' h₁'
#print axioms natural_function_on_chains_eq
