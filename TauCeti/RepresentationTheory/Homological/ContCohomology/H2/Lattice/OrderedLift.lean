/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.Prepend
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicCompletion

/-!
# An ordered section with continuously extendible defect

Lift one generator for each coordinate of the integer lattice. Products of
the corresponding integral powers, taken in a fixed order, yield a section
whose defect extends across completion in both variables.
-/

public noncomputable section

namespace TauCeti.ContCohomology.FibreCoordinates

open Multiplicative

variable {p : ℕ} [Fact p.Prime] {ι M E : Type*} [Finite ι] [Group E]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [TotallyDisconnectedSpace M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [DistribMulAction (Multiplicative (ι → ℤ)) M]
  {π : E →* Multiplicative (ι → ℤ)} (T : FibreCoordinates π M)
  (hM : HasCompactProPCover p (Multiplicative (ι → ℤ_[p])) M)
  (ha : ∀ (x : Multiplicative (ι → ℤ)) (m : M), padicLatticeCast p ι x • m = x • m)

local notation "D" => Multiplicative (ι → ℤ)
local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "f" => padicLatticeCast p ι

omit [Finite ι] in
include hM ha in
private theorem exists_partial [DecidableEq ι] (hπ : Function.Surjective π) (I : Finset ι) :
    ∃ s : D → E, T.Interpolates f p s ∧
      ∀ x i, (π (s x)).toAdd i = if i ∈ I then x.toAdd i else 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, T.interpolates_one f, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨s, hs, es⟩ := ih
    obtain ⟨a, ea⟩ := hπ (ofAdd (Pi.single i 1))
    let A : D →* E := MonoidHom.mk' (fun x ↦ a ^ (x.toAdd i))
      (fun x y ↦ by rw [toAdd_mul, Pi.add_apply, zpow_add])
    refine ⟨fun x ↦ A x * s x, T.interpolates_prepend (isProP_multiplicative_pi_padicInt p ι)
      hM f ha hs a A (fun x ↦ x.toAdd i) (fun _ ↦ rfl) (fun g : Γ ↦ g.toAdd i)
      ((continuous_apply i).comp continuous_toAdd) (fun x ↦ padicLatticeCast_apply p ι x i), ?_⟩
    intro x j
    change (π (a ^ x.toAdd i * s x)).toAdd j = _
    rw [map_mul, map_zpow, ea, toAdd_mul, Pi.add_apply, es]
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h]

include hM ha in
theorem exists_continuous_defect (hπ : Function.Surjective π) :
    ∃ s : D → E, (∀ x, π (s x) = x) ∧ ∃ F : Γ × Γ → M, Continuous F ∧
      ∀ x y, F (f x, f y) = T.defect s x y := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨s, hs, e⟩ := T.exists_partial hM ha hπ Finset.univ
  refine ⟨s, fun x ↦ toAdd.injective (funext fun i ↦ ?_), hs.defect⟩
  simpa using e x i

end TauCeti.ContCohomology.FibreCoordinates
