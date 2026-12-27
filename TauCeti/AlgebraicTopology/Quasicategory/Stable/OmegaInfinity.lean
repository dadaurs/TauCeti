/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopOpposite
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects

/-!
# The functor from spectrum objects to the quasicategory

The functor `Ω^∞ : Sp(C) ⟶ C` takes a spectrum object to the vertex `(0, 0)` of its first loop
square. If `C` is stable, then `Ω^∞` is a trivial fibration, and in particular an equivalence: a
stable quasicategory is its own quasicategory of spectrum objects. A family of spectrum objects
with prescribed first vertices is constructed one loop square at a time, since looping is a trivial
fibration (`SSet.loopSquares.rlp_loop`).

## Main definitions

* `SSet.spectrumObjects.omegaInfinity C`: the functor `Ω^∞ : Sp(C) ⟶ C`.

## Main results

* `SSet.spectrumObjects.rlp_omegaInfinity`: if `C` is stable, then `Ω^∞` is a trivial fibration.
* `SSet.spectrumObjects.isCatEquiv_omegaInfinity`: if `C` is stable, then `Ω^∞` is an equivalence.

## References

* J. Lurie, *Higher Algebra*, Definition 1.4.2.20 and Proposition 1.4.2.21.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite MorphismProperty

namespace SSet.spectrumObjects

variable (C : SSet.{u})

/-- The functor `Ω^∞ : Sp(C) ⟶ C`, which takes a spectrum object to the vertex `(0, 0)` of its
first loop square. -/
noncomputable def omegaInfinity : (spectrumObjects C : SSet) ⟶ C :=
  (spectrumObjects C).ι ≫ evalAt ((staircase.square 0).app _ (square.pt 0 0)) C

lemma omegaInfinity_def : omegaInfinity C =
    (spectrumObjects C).ι ≫ evalAt ((staircase.square 0).app _ (square.pt 0 0)) C := (rfl)

/-- `Ω^∞` takes a spectrum object to the loop object formed by its first loop square. -/
lemma square_zero_loop : square C 0 ≫ loopSquares.loop C = omegaInfinity C := by
  rw [loopSquares.loop_def, square_ι_assoc, pre_app_comp_evalAt, omegaInfinity_def]

variable [Quasicategory C] [C.IsStable]

/-- **`Ω^∞` is a trivial fibration for a stable quasicategory.** -/
theorem rlp_omegaInfinity : (monomorphisms SSet.{u}).rlp (omegaInfinity C) := by
  intro A Z i (_ : Mono i)
  refine ⟨fun {t y} sq ↦ ?_⟩
  let u (n : ℕ) : (spectrumObjects C : SSet) ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C :=
    (spectrumObjects C).ι ≫ (pre (staircase.square n)).app C
  have huv (n) : u n ≫ evalAt (square.pt 1 1) C = u (n + 1) ≫ evalAt (square.pt 0 0) C := by
    simp only [u, Category.assoc]
    rw [pre_app_comp_evalAt, pre_app_comp_evalAt, staircase.square_app_one_one]
  have hu (n) (z) : IsLoopSq (ihomObj₀Equiv _ C ((u n).app _ z)) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ihomObj₀Equiv_pre_app_app]
    exact (mem_iff _).1 z.property n
  -- The extensions of the family of squares `n`.
  let P (n : ℕ) := {l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C //
    i ≫ l = t ≫ u n ∧ ∀ z : Z _⦋0⦌, IsLoopSq (ihomObj₀Equiv _ C (l.app _ z))}
  have step (n : ℕ) (x : Z ⟶ C) (hx : t ≫ u n ≫ evalAt (square.pt 0 0) C = i ≫ x) :
      ∃ l : P n, l.val ≫ evalAt (square.pt 0 0) C = x := by
    obtain ⟨l, h₁, h₂, h₃⟩ := IsStable.exists_extension_of_isLoopSq i (t ≫ u n) x
      ((Category.assoc _ _ _).trans hx) fun a ↦ hu n (t.app _ a)
    exact ⟨⟨l, h₁, h₃⟩, h₂⟩
  obtain ⟨l₀, hl₀⟩ := step 0 y (by
    rw [← sq.w, omegaInfinity_def, Category.assoc, pre_app_comp_evalAt])
  choose next hnext using fun (n : ℕ) (l : P n) ↦ step (n + 1)
    (l.val ≫ evalAt (square.pt 1 1) C) (by
      rw [← huv, reassoc_of% l.property.1])
  let v (n : ℕ) : P n := n.rec l₀ next
  let L : Z ⟶ (ihom staircase.{u}).obj C := staircase.lift (fun n ↦ (v n).val) fun n ↦
    (hnext n (v n)).symm
  have hL (n) : L ≫ (pre (staircase.square n)).app C = (v n).val := staircase.lift_pre _ _ _
  refine ⟨⟨⟨lift L fun z n ↦ ?_, hom_ext fun n ↦ ?_, ?_⟩⟩⟩
  · rw [← ihomObj₀Equiv_pre_app_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hL]
    exact (v n).property.2 z
  · rw [Category.assoc, lift_ι_assoc, hL]
    exact (v n).property.1
  · rw [omegaInfinity_def, lift_ι_assoc, ← pre_app_comp_evalAt, reassoc_of% hL]
    exact hl₀

/-- **A stable quasicategory is its own quasicategory of spectrum objects** (HA Proposition
1.4.2.21): if `C` is stable, then `Ω^∞ : Sp(C) ⟶ C` is an equivalence. -/
theorem isCatEquiv_omegaInfinity : IsCatEquiv (omegaInfinity C) :=
  .of_rlp (rlp_omegaInfinity C)

end SSet.spectrumObjects
