/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Integer
public import TauCeti.Algebra.Homology.AlternatingCochain
public import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv

/-!
# Normalization of continuous cochains of the trivial group

Evaluation on the unique tuple identifies the cochain complex with the
alternating constant complex. Its contraction extends by zero, giving a
homotopy equivalence with the coefficient module concentrated in degree zero.
-/

public noncomputable section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G]
  (X : TopRep.{max v w} k G) (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)

/-- Evaluation on the unique tuple. -/
def trivialCochainEquiv (n : ℕ) : C(Fin n → G, X.V) ≃ₗ[k] X.V where
  toFun c := c 1
  invFun x := ContinuousMap.const _ x
  left_inv c := ContinuousMap.ext fun q ↦ congrArg c (Subsingleton.elim _ q)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trivialCochain_d (n : ℕ) (c : C(Fin n → G, X.V)) (g : Fin (n + 1) → G) :
    ((continuousInhomogeneousCochains X hX).d n (n + 1)).hom c g =
      if Even n then 0 else c 1 := by
  rw [continuousInhomogeneousCochains_d_apply, Subsingleton.elim (g 0) 1, map_one,
    Subsingleton.elim (Fin.tail g) 1]
  have h (j : Fin (n + 1)) : Fin.contractNth j (· * ·) g = 1 := Subsingleton.elim _ _
  simp only [h, pow_succ, mul_neg_one, ← Finset.sum_smul, Finset.sum_neg_distrib,
    Fin.sum_neg_one_pow, Nat.even_add_one]
  by_cases hn : Even n <;> simp [hn, -Nat.not_even_iff_odd]

/-- Explicit alternating differential for cochains of a trivial group. -/
def trivialCochainsIso :
    continuousInhomogeneousCochains X hX ≅ alternatingConstant (ModuleCat.of k X.V) :=
  Hom.isoOfComponents (fun n ↦ (trivialCochainEquiv X n).toModuleIso) (by
    rintro n _ rfl
    rw [alternatingConstant_d]
    ext c
    change _ = ((continuousInhomogeneousCochains X hX).d n (n + 1)).hom c 1
    rw [trivialCochain_d]
    split <;> rfl)

/-- Normalization to the coefficient module in degree zero, before extension by zero. -/
def trivialCochainsHomotopyEquiv :
    HomotopyEquiv (continuousInhomogeneousCochains X hX)
      ((single₀ (ModuleCat k)).obj (ModuleCat.of k X.V)) :=
  (HomotopyEquiv.ofIso (trivialCochainsIso X hX)).trans
    (alternatingConstantHomotopyEquiv _)

/-- Normalization of the integer-indexed continuous complex for a trivial group. -/
def trivialCochainsIntHomotopyEquiv :
    HomotopyEquiv (continuousCochainsInt X hX)
      ((single (ModuleCat k) (.up ℤ) 0).obj (ModuleCat.of k X.V)) :=
  ((trivialCochainsHomotopyEquiv X hX).extend embeddingUpNat).trans
    (HomotopyEquiv.ofIso (extendSingleIso embeddingUpNat _ 0 0 rfl))

end TopRep
