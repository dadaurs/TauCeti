/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumSteps

/-!
# Changing the scalars on the conjugate filtration

Once the structural map and the reduced Frobenius have the same
range, their submodule lattices agree. This transfers the divided-power
law stated over the geometric coefficient ring to the twisted reduction.
-/

public noncomputable section

open Ideal

universe v

namespace TauCeti.Prismatic.Nygaard

variable {A S : Type v} [CommRing A] [CommRing S] {d : A} {φ : A →+* A}

local notation "L" => (A ⧸ span (singleton d))
local notation "V" => twist φ L
local notation "π" => Ideal.Quotient.mk (span (singleton d))
local notation "G" => RingHom.comp π φ

variable [Algebra S (A ⧸ span {d})] (h : Set.range (algebraMap S (A ⧸ span {d})) =
  Set.range ((Ideal.Quotient.mk (span {d})).comp φ))

/-- Reinterpret a submodule over the coefficient ring as a twisted
submodule, without changing its underlying elements. -/
def coordinateScalars : Submodule S L ≃o Submodule A V where
  toFun W := {
    carrier := (W : Set L)
    zero_mem' := W.zero_mem
    add_mem' := W.add_mem
    smul_mem' := by
      intro a x hx
      change G a * (show L from x) ∈ W
      have ha : G a ∈ Set.range (algebraMap S L) := by rw [h]; exact Set.mem_range_self _
      obtain ⟨s, hs⟩ := ha
      rw [← hs, ← Algebra.smul_def]
      exact W.smul_mem s hx }
  invFun W := {
    carrier := (W : Set V)
    zero_mem' := W.zero_mem
    add_mem' := W.add_mem
    smul_mem' := by
      intro s x hx
      have hs : algebraMap S L s ∈ Set.range G := by rw [← h]; exact Set.mem_range_self _
      obtain ⟨a, ha⟩ := hs
      rw [Algebra.smul_def, ← ha]
      exact W.smul_mem a hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem coordinateScalars_span (x : L) :
    coordinateScalars h (Submodule.span S {x}) = Submodule.span A {(show V from x)} := by
  ext y
  change (show L from y) ∈ Submodule.span S {x} ↔ _
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, rfl⟩
    have hs : algebraMap S L s ∈ Set.range G := by rw [← h]; exact Set.mem_range_self _
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, by rw [Algebra.smul_def, ← ha]; rfl⟩
  · rintro ⟨a, rfl⟩
    have ha : G a ∈ Set.range (algebraMap S L) := by rw [h]; exact Set.mem_range_self _
    obtain ⟨s, hs⟩ := ha
    exact ⟨s, by rw [Algebra.smul_def, hs]; rfl⟩

include h in
/-- The image of the structural ring gives the zeroth step. Successive
grades need only satisfy the divided power relation in the quotient. -/
theorem cyclicDividedGrades_of_coefficients (W : ℕ → Submodule S L) (x : A)
    (hz : (W 0 : Set L) = Set.range (algebraMap S L))
    (hs : ∀ n, ∃ g : L, W (n + 1) = W n ⊔ Submodule.span S {g} ∧
      ((n + 1).factorial : L) * g - π (x ^ (n + 1)) ∈ W n) :
    CyclicDividedGrades φ d x (fun n ↦ coordinateScalars h (W n)) := by
  have hz' : W 0 = Submodule.span S {π 1} := by
    ext y
    change y ∈ (W 0 : Set L) ↔ _
    rw [hz, Submodule.mem_span_singleton, map_one]
    simp only [Set.mem_range, Algebra.smul_def, mul_one]
  constructor
  · rw [hz', coordinateScalars_span]
  · intro n
    obtain ⟨g, hg, hp⟩ := hs n
    refine ⟨g, ?_, ?_⟩
    · rw [hg, SupHomClass.map_sup, coordinateScalars_span]
    · change G ((n + 1).factorial : A) * g - π (x ^ (n + 1)) ∈ W n
      rwa [map_natCast]

end TauCeti.Prismatic.Nygaard
