/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardImageFaithful

/-!
# Flat descent for the two conditions on a good filtration

Assume an ideal family begins at the unit ideal and has the required
Frobenius divisibility. Its comparison maps are injective with the
specified images if and only if both conditions hold after faithfully
flat base change along a Frobenius pushout. The target image family is
extended using Frobenius scalars. This concerns ordinary base change.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B}
  {d : A} {e : B} (hd : IsRegular d)
  (M : ℕ → Ideal A) (hM : ∀ i, M i ≤ fil φ (span {d}) i)
  (h₀ : M 0 = ⊤) (L : ℕ → AddSubgroup (A ⧸ span {d}))

local notation "G" => grDividedFrobeniusOfLE φ hd M hM

include h₀

/-- Separate recognition of the ideals from the computation of the image. -/
theorem injective_and_range_iff :
    (∀ i, Function.Injective (G i) ∧ (G i).toAddMonoidHom.range = L i) ↔
      M = fil φ (span {d}) ∧ ∀ i, (grDividedFrobenius φ hd i).toAddMonoidHom.range = L i := by
  rw [forall_and, ← eq_fil_iff_grDividedFrobeniusOfLE_injective φ hd M hM h₀]
  refine and_congr_right fun h ↦ ?_
  subst M
  have heq (i : ℕ) :
      grDividedFrobeniusOfLE φ hd (fil φ (span {d})) hM i = grDividedFrobenius φ hd i := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [grDividedFrobeniusOfLE_mk, grDividedFrobenius_mk]
  simp only [heq]

variable [Algebra A B] [Module.FaithfullyFlat A B] (h : IsFrobeniusPushout φ ψ)
  (he : IsRegular e) (heq : algebraMap A B d = e)
  (hJ : (span {d}).map (algebraMap A B) = span {e})
  (hL : ∀ i, ∀ a : A, ∀ x ∈ L i, Ideal.Quotient.mk (span {d}) (φ a) * x ∈ L i)

local notation "ρ" => Ideal.quotientMap (span {(e : B)}) (algebraMap A B)
  (map_le_iff_le_comap.mp (le_of_eq hJ))
local notation "H" => grDividedFrobeniusOfLE ψ he (fun i ↦ Ideal.map (algebraMap A B) (M i))
  (map_le_fil h hJ M hM)

include heq hL in
/-- The entire good filtration test, ascending and descending. -/
theorem injective_and_range_iff_map :
    (∀ i, Function.Injective (G i) ∧ (G i).toAddMonoidHom.range = L i) ↔
      ∀ i, Function.Injective (H i) ∧ (H i).toAddMonoidHom.range = extendImage ψ ρ (L i) := by
  have hzero : (M 0).map (algebraMap A B) = ⊤ := by rw [h₀, Ideal.map_top]
  rw [injective_and_range_iff hd M hM h₀ L,
    injective_and_range_iff he _ (map_le_fil h hJ M hM) hzero (fun i ↦ extendImage ψ ρ (L i))]
  refine and_congr ?_ (forall_congr' fun i ↦
    range_grDividedFrobenius_eq_iff_map h heq hJ (L i) (hL i) hd he i)
  rw [funext_iff, funext_iff (f := fun i ↦ Ideal.map (algebraMap A B) (M i))]
  exact forall_congr' fun i ↦ (map_eq_fil_iff h hJ (M i) i).symm

end TauCeti.Prismatic.Nygaard
