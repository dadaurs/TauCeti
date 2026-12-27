/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.InhomogeneousChain

/-!
# Evaluation of the Alexander–Whitney pairing

Evaluate the recursive pairing on the continuous resolution by splitting a tuple
at the common vertex of the front and back faces.
-/

public section

namespace TauCeti.TopPairing

open TopRep

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{max v w} k G} (P : TopPairing X Y Z)

theorem resolutionEval_pointwise (n : ℕ) (a : X.V) (b : (resolutionX Y n).V)
    (t : Fin n → G) :
    resolutionEval Z n (P.pointwise n n rfl (a, b)) t =
      P.bil a (resolutionEval Y n b t) := by
  induction n with
  | zero => rw [resolutionEval_zero_apply, resolutionEval_zero_apply, pointwise_zero_apply]
  | succ n ih =>
    rw [resolutionEval_succ_apply, pointwise_succ_apply, resolutionEval_succ_apply, ih]

theorem resolutionEval_resolutionCup (m n l : ℕ) (h : l = n + m)
    (a : (resolutionX X (m + 1)).V) (b : (resolutionX Y (n + 1)).V)
    (t : Fin (l + 1) → G) :
    resolutionEval Z (l + 1) (P.resolutionCup m n l h (a, b)) t =
      P.bil (resolutionEval X (m + 1) a (fun i ↦ t ⟨i, by omega⟩))
        (resolutionEval Y (n + 1) b (fun i ↦ t ⟨m + i.val, by omega⟩)) := by
  subst l
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    rw [resolutionEval_succ_apply, resolutionCup_zero_apply, resolutionEval_pointwise,
      resolutionEval_succ_apply, resolutionEval_zero_apply, resolutionEval_succ_apply]
    simp only [Nat.zero_add]
    rfl
  | succ m ih =>
    simp only [Nat.add_succ n m]
    rw [resolutionEval_succ_apply, resolutionCup_succ_apply, ih,
      resolutionEval_succ_apply X (m + 1)]
    congr 2
    apply congrArg
    funext i
    unfold Fin.tail
    apply congrArg t
    exact Fin.ext (by simp; omega)

variable [LocallyCompactSpace G]
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)

/-- The first block acts on the second cochain by its ordered product. -/
theorem inhomCup_eval (m n : ℕ) (x : C(Fin m → G, X.V)) (y : C(Fin n → G, Y.V))
    (g : Fin (m + n) → G) :
    P.inhomCup hX hY hZ m n x y g =
      P.bil (x (g ∘ Fin.castAdd n))
        (Y.ρ (Fin.partialProd g ⟨m, by omega⟩) (y (g ∘ Fin.natAdd m))) := by
  rw [inhomCup_apply, homogeneousCochainsLinearEquiv_apply, coe_cupCochain,
    resolutionCupPairing_apply, coe_homogeneousCochainsLinearEquiv_symm_apply,
    coe_homogeneousCochainsLinearEquiv_symm_apply, resolutionEval_resolutionCup,
    resolutionEval_homogenization, resolutionEval_homogenization]
  have h₁ : (fun i : Fin m ↦ (Fin.partialProd g ⟨i.castSucc, by omega⟩)⁻¹ *
      Fin.partialProd g ⟨i.succ, by omega⟩) = g ∘ Fin.castAdd n :=
    funext fun i ↦ Fin.partialProd_right_inv g (Fin.castAdd n i)
  have h₂ : (fun i : Fin n ↦ (Fin.partialProd g ⟨m + i.castSucc.val, by omega⟩)⁻¹ *
      Fin.partialProd g ⟨m + i.succ.val, by omega⟩) = g ∘ Fin.natAdd m :=
    funext fun i ↦ Fin.partialProd_right_inv g (Fin.natAdd m i)
  rw [h₁, h₂]
  simp

end TauCeti.TopPairing
