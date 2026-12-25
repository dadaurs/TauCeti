import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import Mathlib.Tactic.Linter
import Batteries.Linter
open TensorProduct TauCeti Ideal Ideal.Filtration
section
variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
example [I.IsMaximal] (F G : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (h₀ : s 0 = 0)
    (hFG : ∀ i ≤ h, F.N i = G.N (s i)) (x : F.detLine h) :
    detLineAdicEquiv G (h := s h) (by rw [← h₀, ← hFG 0 h.zero_le, hF₀])
      (by rw [← hFG h le_rfl, hFh]) (Ideal.Filtration.detLineRefineOfEqZero hs hFG h₀ x) =
      detLineAdicEquiv F hF₀ hFh x := detLineAdicEquiv_detLineRefineOfEqZero hF₀ hFh hs h₀ hFG x
example [I.IsMaximal] {M' : Type*} [AddCommGroup M'] [Module A M']
    (e : M ≃ₗ[A] M') (F : I.Filtration M) (G : I.Filtration M')
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (hG₀ : G.N 0 = ⊤) (hGh : G.N h = ⊥)
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) (x : F.detLine h) :
    detLineAdicEquiv G hG₀ hGh (Ideal.Filtration.detLineCongr e hG x) =
      adicDetCongr I e (detLineAdicEquiv F hF₀ hFh x) := by
  simp [hF₀, hFh]
example [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥)
    (Y : AdaptedFamily F h)
    (x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (hx : ∀ a : Fin h, (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j)) :
    (detLineAdicEquiv F h₀ hh (PiTensorProduct.tprod (A ⧸ I) x) :
        ExteriorAlgebra (A ⧸ I) (AdicGraded I M)) =
      (List.ofFn fun a : Fin h ↦ ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev) fun j ↦
        adicSymbol I (Y.deg a.rev j) ⟨(Y.elt a.rev j : M), Y.mem_adic a.rev j⟩).prod :=
  coe_detLineAdicEquiv_tprod h₀ hh Y hx
end
#print axioms Ideal.Filtration.detLineAdicEquiv_detLineRefineOfEqZero
#print axioms Ideal.Filtration.detLineAdicEquiv_detLineCongr
#print axioms Ideal.Filtration.coe_detLineAdicEquiv_tprod
#print axioms Ideal.DemazureFiltration.detLineAdicEquiv
#lint in TauCeti
