/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDividedSpan
public import Mathlib.LinearAlgebra.Basis.Basic

-- Use the defining span of the first several divided powers.
import all TauCeti.RingTheory.Prismatic.NygaardDividedSpan

/-!
# Bases and successive quotients of the divided-power spans

The finite steps have the expected bases. On successive quotients
one gets a copy of the coefficient ring with a specified generator.
-/

public noncomputable section

open Submodule

namespace TauCeti.Prismatic.Nygaard

variable {S L : Type*} [CommRing S] [CommRing L] [Algebra S L]
  {g : ℕ → L} (h : LinearIndependent S g) (n : ℕ)

local notation "W" => dividedSpan S g

/-- The divided powers through index `n` as a basis of the step. -/
def dividedSpanBasis : Module.Basis (Set.Iic n) S (W n) :=
  let a := Module.Basis.span (h.comp _ (Subtype.val_injective (p := (· ∈ Set.Iic n))))
  a.map (LinearEquiv.ofEq _ _ (by rw [dividedSpan, Set.image_eq_range]; rfl))

theorem dividedSpanBasis_apply (i : Set.Iic n) :
    (dividedSpanBasis h n i : L) = g i := by
  rw [dividedSpanBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  exact Module.Basis.coe_span_apply _ _

/-- The previous step as a submodule of the next one. -/
def previousSpan (S : Type*) [CommRing S] [Algebra S L] (g : ℕ → L) (n : ℕ) :
    Submodule S (dividedSpan S g (n + 1)) :=
  (dividedSpan S g n).comap (dividedSpan S g (n + 1)).subtype

local notation "M" => previousSpan S g n

include h in
theorem smul_mem_dividedSpan_iff (c : S) : c • g (n + 1) ∈ W n ↔ c = 0 := by
  constructor
  · intro hc
    have hd : Disjoint (Set.Iic n) {n + 1} := by simp
    have hz := Submodule.disjoint_def.mp (h.disjoint_span_image hd) _ hc
      (Submodule.smul_mem _ c (subset_span (Set.mem_image_of_mem g (Set.mem_singleton _))))
    exact linearIndependent_iff'.mp h {n + 1} (fun _ ↦ c) (by simpa using hz)
      _ (Finset.mem_singleton_self _)
  · rintro rfl
    rw [zero_smul]
    exact zero_mem _

/-- Identification of the successive quotient via the class of `g (n+1)`. -/
def dividedSpanGradeEquiv : S ≃ₗ[S] ((W (n + 1)) ⧸ M) :=
  LinearEquiv.ofBijective ((M).mkQ.comp
    (LinearMap.toSpanSingleton S _ ⟨g (n + 1), mem_dividedSpan S g le_rfl⟩)) (by
      constructor
      · intro c d he
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.mkQ_apply, Submodule.Quotient.eq] at he
        change c • g (n + 1) - d • g (n + 1) ∈ W n at he
        rw [← sub_smul, smul_mem_dividedSpan_iff h] at he
        exact sub_eq_zero.mp he
      · intro y
        obtain ⟨z, rfl⟩ := (M).mkQ_surjective y
        have hz := (dividedSpan_succ S g n).le z.property
        obtain ⟨x, hx, w, hw, he⟩ := Submodule.mem_sup.mp hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        refine ⟨c, Eq.symm ?_⟩
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq]
        change z.val - c • g (n + 1) ∈ W n
        rwa [← he, add_sub_cancel_right])

theorem dividedSpanGradeEquiv_one :
    dividedSpanGradeEquiv h n 1 =
      (M).mkQ ⟨g (n + 1), mem_dividedSpan S g le_rfl⟩ := by
  change (M).mkQ ((1 : S) • _) = _
  rw [one_smul]

end TauCeti.Prismatic.Nygaard
