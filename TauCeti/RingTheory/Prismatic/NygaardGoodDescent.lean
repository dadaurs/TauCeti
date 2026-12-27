/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.GoodFiltration
public import TauCeti.RingTheory.Prismatic.NygaardFlatBaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Flat.Ideal

/-!
# Faithfully flat descent of the Nygaard recognition criterion

For a flat relative Frobenius isomorphism, the one-step intersection
criterion for a good filtration ascends. It descends along a faithfully
flat map. The result is degreewise and does not assume that the family
starts at the unit ideal or that the two generators are compatible.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {φ : A →+* A} {ψ : B →+* B} {I : Ideal A} {J : Ideal B}
  (h : IsFrobeniusPushout φ ψ) (hJ : I.map (algebraMap A B) = J)

local notation "ι" => algebraMap A B

include h hJ

/-- Nygaard divisibility ascends without a flatness assumption. -/
theorem map_le_fil (M : ℕ → Ideal A) (hM : ∀ i, M i ≤ fil φ I i) (i : ℕ) :
    (M i).map ι ≤ fil ψ J i :=
  map_le_iff_le_comap.mpr ((hM i).trans (fil_le_comap_fil h.commutes hJ.le i))

/-- Equality to a filtration step descends under faithfully flat base change. -/
theorem map_eq_fil_iff [Module.FaithfullyFlat A B] (K : Ideal A) (i : ℕ) :
    K.map ι = fil ψ J i ↔ K = fil φ I i := by
  rw [← hJ, ← map_fil_of_flat h, Ideal.map_injective_of_faithfullyFlat.eq_iff]

omit hJ

variable {d : A} {e : B} (hd : IsRegular d) (he : IsRegular e)
  (heq : (span {d}).map (algebraMap A B) = span {e})
  (M : ℕ → Ideal A) (hM : ∀ i, M i ≤ fil φ (span {d}) i)

local notation "G" => grDividedFrobeniusOfLE φ hd M hM
local notation "H" => grDividedFrobeniusOfLE ψ he (fun i ↦ Ideal.map ι (M i))
  (map_le_fil h heq M hM)

/-- A flat Frobenius pushout preserves injectivity of the comparison in
any one grade. -/
theorem grDividedFrobeniusOfLE_injective_map [Module.Flat A B] {i : ℕ}
    (hi : Function.Injective (G i)) : Function.Injective (H i) := by
  rw [grDividedFrobeniusOfLE_injective_iff] at hi ⊢
  rw [← heq, ← map_fil_of_flat h, ← Module.Flat.map_algebraMap_inf]
  exact map_mono hi

/-- Faithful flatness detects injectivity of the individual comparison. -/
theorem grDividedFrobeniusOfLE_injective_map_iff [Module.FaithfullyFlat A B] (i : ℕ) :
    Function.Injective (H i) ↔ Function.Injective (G i) := by
  refine ⟨fun hi ↦ ?_, grDividedFrobeniusOfLE_injective_map h hd he heq M hM⟩
  rw [grDividedFrobeniusOfLE_injective_iff] at hi ⊢
  rw [← heq, ← map_fil_of_flat h, ← Module.Flat.map_algebraMap_inf,
    map_le_iff_le_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at hi
  exact hi

include hd in
/-- Detection of the Nygaard filtration by the graded maps over a
faithfully flat cover. -/
theorem eq_fil_iff_injective_map [Module.FaithfullyFlat A B] (h₀ : M 0 = ⊤) :
    M = fil φ (span {d}) ↔ ∀ i, Function.Injective (H i) := by
  rw [eq_fil_iff_grDividedFrobeniusOfLE_injective φ hd M hM h₀]
  exact forall_congr' fun i ↦ (grDividedFrobeniusOfLE_injective_map_iff h hd he heq M hM i).symm

end TauCeti.Prismatic.Nygaard
