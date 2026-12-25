import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import Batteries.Tactic.Lint
open TauCeti TauCeti.AffineGrassmannian CategoryTheory
#lint in TauCeti
#print axioms mem_wittTypeSubfunctor_of_isVCover
#print axioms mem_wittTypeSubfunctor_of_injective
#print axioms exists_ideal_map_mem_wittTypeSubfunctor_iff
#print axioms hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq
#print axioms mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE
universe u
-- statements as in Stmts83
example {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} {A : PerfAlg.{u} p} {κ : Type} [_root_.Finite κ] {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) (Λ : WittLattice n A)
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := mem_wittTypeSubfunctor_of_isVCover f hf h
example {p : ℕ} [Fact p.Prime] {n : ℕ} {K K' : Type u} [Field K] [CharP K p]
    [PerfectRing K p] [Field K'] [CharP K' p] [PerfectRing K' p] (φ : K →+* K') (μ : Fin n → ℕ)
    (Λ : ProjectiveLattice (WittVector p K) (Localization.Away (p : WittVector p K))
      (Fin n → Localization.Away (p : WittVector p K))) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔ Λ.HasQuotientTypeLE μ :=
  hasQuotientTypeLE_awayNatCastBaseChange_map_iff φ μ Λ
