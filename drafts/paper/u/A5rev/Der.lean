import Mathlib
import TauCeti.LinearAlgebra.FiniteDimensional.Pencil
open scoped TensorProduct
open Submodule
theorem X {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {C : ℕ → Submodule K V} (hC : Monotone C) (a : ℕ → ℕ)
    {F F' : Submodule K V}
    (hdim : Module.finrank K F = Module.finrank K F') (hne : F ≠ F')
    (hF : ∀ m, a m ≤ Module.finrank K ↥(F ⊓ C m)) (hF' : ∀ m, a m ≤ Module.finrank K ↥(F' ⊓ C m)) :
    ∃ (H : Submodule K V) (x y : V), F = H ⊔ K ∙ x ∧ x ∉ H ∧ y ∉ F ∧
      Module.finrank K ↥(F ⊓ F') < Module.finrank K ↥((H ⊔ K ∙ y) ⊓ F') ∧
      ∀ (L : Type*) [Field L] [Algebra K L] (s t : L), (s, t) ≠ 0 → ∀ m,
        a m ≤ Module.finrank L ↥((H.baseChange L ⊔ L ∙ (s ⊗ₜ[K] x + t ⊗ₜ[K] y)) ⊓
          (C m).baseChange L) := by
  obtain ⟨H, x, y, h1, h2, h3, h4, h5⟩ := exists_pencil_le_finrank_inf_baseChange
    hC.isChain_range (a := a) (fun h ↦ hne (eq_of_le_of_finrank_eq h hdim))
    (fun h ↦ hne (eq_of_le_of_finrank_eq h hdim.symm).symm) hF hF'
  exact ⟨H, x, y, h1, h2, h3, finrank_lt_finrank_of_lt h4, fun L _ _ ↦ h5 L⟩
#print axioms X
