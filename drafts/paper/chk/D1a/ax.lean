import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.LinearIndependent.Sigma
import TauCeti.LinearAlgebra.ExteriorAlgebra.WedgeKer
import TauCeti.LinearAlgebra.Matrix.Determinant.WeightTriangular
import Lean
open Lean Elab Command TensorProduct TauCeti
run_cmd do
  let env ← getEnv
  let mods := #[`TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Graded,`TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Adapted,`TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic,`TauCeti.LinearAlgebra.LinearIndependent.Sigma,`TauCeti.LinearAlgebra.ExteriorAlgebra.WedgeKer,`TauCeti.LinearAlgebra.Matrix.Determinant.WeightTriangular]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no {m}"
    for c in env.header.moduleData[i]!.constNames do
      n := n+1
      let ax ← liftCoreM (collectAxioms c)
      for a in ax do
        unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do logInfo m!"{c}: {a}"
  logInfo m!"checked {n}"
-- duplicate check
example {A : Type*} [CommRing A] {I : Ideal A} [I.IsMaximal] {M : Type*} [AddCommGroup M] [Module A M]
   {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces] {h : ℕ}
    {z : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1))}
    (hz : ∀ a, z a ≠ 0) : (PiTensorProduct.tprod (A ⧸ I) z : F.detLine h) ≠ 0 :=
  PiTensorProduct.tprod_ne_zero hz
example {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
   {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces]  (n : ℕ)
    (x : ∀ c : ℕ, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient c (c + 1))) :
    F.detLineSuccEquiv n (PiTensorProduct.tprod (A ⧸ I) (fun c : Fin n ↦ x c) ⊗ₜ x n) =
      PiTensorProduct.tprod (A ⧸ I) fun c : Fin (n + 1) ↦ x c :=
  ((LinearEquiv.symm_apply_eq _).1 (F.detLineSuccEquiv_symm_tprod n fun c ↦ x c)).symm
section
variable {A : Type*} [CommRing A] (I : Ideal A) {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
example (e : M ≃ₗ[A] M') : (I.adicGradedCongr e).symm = I.adicGradedCongr e.symm := by simp
example : I.adicGradedCongr (.refl A M) = .refl _ _ := by simp
example : I.adicDetCongr (.refl A M) = .refl _ _ := by simp
example : I.adicGradedCongr (.refl A M) = .refl _ _ := LinearEquiv.toLinearMap_injective (by simp)
example (e : M ≃ₗ[A] M') : (I.adicGradedCongr e).symm = I.adicGradedCongr e.symm := rfl
end
section
variable {n R Γ : Type*} [Fintype n] [DecidableEq n] [CommRing R] [AddCommMonoid Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {M : Matrix n n R} {r c : n → Γ}
open Matrix
example (hM : ∀ i j, c j < r i → M i j = 0) (hdet : M.det ≠ 0) :
    ∑ i, r i ≤ ∑ j, c j := by
  rw [det_apply'] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  rw [← Equiv.sum_comp σ r]
  refine Finset.sum_le_sum fun j _ ↦ not_lt.1 fun hj ↦ hσ ?_
  rw [Finset.prod_eq_zero (f := fun i ↦ M (σ i) i) (Finset.mem_univ j) (hM _ _ hj), mul_zero]
end
