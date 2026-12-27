/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic

/-!
# Cup products in lattice coordinates

For trivial actions and any continuous biadditive pairing, evaluation of the
degree-one cup on two basis directions is the alternating product of the
two pairs of coefficients. No division by two is needed.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {R ι M N P : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Fintype ι] [LinearOrder ι]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
  [Module R M] [ContinuousSMul R M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T2Space N]
  [Module R N] [ContinuousSMul R N]
  [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction (Multiplicative (ι → R)) M] [ContinuousSMul (Multiplicative (ι → R)) M]
  [DistribMulAction (Multiplicative (ι → R)) N] [ContinuousSMul (Multiplicative (ι → R)) N]
  [DistribMulAction (Multiplicative (ι → R)) P] [ContinuousSMul (Multiplicative (ι → R)) P]
  (hM : ∀ (g : Multiplicative (ι → R)) (m : M), g • m = m)
  (hN : ∀ (g : Multiplicative (ι → R)) (n : N), g • n = n)
  (hP : ∀ (g : Multiplicative (ι → R)) (a : P), g • a = a)
  (hd : DenseRange (Int.cast : ℤ → R))
  (μ : M →+ N →+ P) (hμ : Continuous fun a : M × N ↦ μ a.1 a.2)

theorem latticeH2Eval_cup (x : H1 (Multiplicative (ι → R)) M)
    (y : H1 (Multiplicative (ι → R)) N) (q : {q : ι × ι // q.1 < q.2}) :
    latticeH2Eval hP (explicitCup11 _ M N P μ hμ
      (fun g m n ↦ by rw [hM, hN, hP]) x y) q =
      μ (latticeH1Equiv hM hd x q.val.1) (latticeH1Equiv hN hd y q.val.2) -
      μ (latticeH1Equiv hM hd x q.val.2) (latticeH1Equiv hN hd y q.val.1) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    induction y using QuotientAddGroup.induction_on with
    | _ b =>
      simp only [explicitCup11_mk, latticeH2Eval_mk, latticeH1Equiv_mk, hN]

variable [Module R P] [ContinuousSMul R P]

omit [T2Space M] [T2Space N] in
/-- Coordinate products themselves represent the elementary classes of the section. -/
theorem latticeCocycle_cup_single (i j : ι) (m : M) (n : N)
    (hbil : ∀ (r s : R), μ (r • m) (s • n) = (r * s) • μ m n) :
    explicitCup11 _ M N P μ hμ (fun g x y ↦ by rw [hM, hN, hP])
      (latticeCocycle hM (Pi.single i m)) (latticeCocycle hN (Pi.single j n)) =
        H2pi _ _ (latticeZ2Term hP i j (μ m n)) := by
  rw [explicitCup11_mk]
  apply congrArg (H2pi _ _)
  apply Subtype.ext
  funext ⟨g, h⟩
  simp [hN, hbil, Pi.single_apply, smul_ite]

end TauCeti.ContCohomology
