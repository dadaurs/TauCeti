module
import TauCeti.RingTheory.Filtration.Demazure.Incidence
import TauCeti.Algebra.Order.BigOperators.Sum.Min
open Finset
-- the form of Stmts83
theorem old {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {M : Type*} [AddCommGroup M] [Module R M] {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}
    (f : M ≃ₗ[R] ∀ l, R ⧸ IsLocalRing.maximalIdeal R ^ ν l) (hsum : ∑ j, μ j = ∑ l, ν l)
    {ϖ : R} (hϖ : Irreducible ϖ) (P : Submodule R M)
    (hP : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≤ P)
    (hlen : Module.length R (M ⧸ P) = #{j | 0 < μ j}) :
    Nonempty ((IsLocalRing.maximalIdeal R).DemazureFiltration (μ - 1) P) ↔
      ∀ k, ((∑ j, min k (μ j - 1) + ∑ l, (ν l - k) + #{l | 0 < ν l} : ℕ) : ℕ∞) ≤
        (∑ j, μ j + #{l | k < ν l} : ℕ) +
          Module.length R (↥(P ⊓ (IsLocalRing.maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)).comap
            (ϖ ^ k • LinearMap.id)) ⧸
              (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).comap (Submodule.subtype _)) := by
  rw [Ideal.DemazureFiltration.nonempty_sub_one_iff_of_linearEquiv hϖ hP f hsum hlen]
  refine forall_congr' fun k ↦ ?_
  have h₁ := sum_min_add_one univ ν k
  have h₂ : ∑ l, min k (ν l) + ∑ l, (ν l - k) = ∑ l, ν l := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun l _ ↦ by omega
  have h (c : ℕ∞) : ∀ a b a' b' : ℕ, (a + b' = a' + b) → ((a : ℕ∞) ≤ b + c ↔ (a' : ℕ∞) ≤ b' + c) := by
    intro a b a' b' h
    cases c with
    | top => simp
    | coe c => norm_cast; omega
  exact h _ _ _ _ _ (by omega)
#print axioms old
