/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Comparing a cochain complex with a two-term model

A map to a complex concentrated in degrees zero and one is a quasi-isomorphism
if it is bijective in degree zero, bijective on degree-one cocycles, and the
source is exact outside those degrees.
-/

public section

namespace CochainComplex

open CategoryTheory HomologicalComplex

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}

/-- An elementwise criterion allowing the map in degree one to have a kernel
away from cocycles. -/
theorem quasiIso_to_twoTerm (f : K ⟶ L)
    (hk : ∀ n, n ≠ 0 → n ≠ 1 → K.ExactAt n)
    (hl : ∀ n, n ≠ 0 → n ≠ 1 → Subsingleton (L.X n))
    (h₀ : Function.Bijective (f.f 0))
    (hi : ∀ x, K.d 1 2 x = 0 → f.f 1 x = 0 → x = 0)
    (hs : ∀ y, ∃ x, K.d 1 2 x = 0 ∧ f.f 1 x = y) : QuasiIso f := by
  constructor
  intro n
  by_cases h : n = 0
  · subst n
    apply (CochainComplex.moduleCat_quasiIsoAt_iff f 0).mpr
    constructor
    · intro y hy
      obtain ⟨x, rfl⟩ := h₀.surjective y
      refine ⟨x, hi _ (K.d_comp_d_apply 0 1 2 x) ?_, 0, by rw [map_zero, sub_self]⟩
      exact (Hom.comm_apply f 0 1 x).symm.trans hy
    · intro x _ b hb
      refine ⟨0, h₀.injective ?_⟩
      rw [map_zero, map_zero, ← hb, (hl (0 - 1) (by decide) (by decide)).elim b 0, map_zero]
  by_cases h' : n = 1
  · subst n
    apply (CochainComplex.moduleCat_quasiIsoAt_iff f 1).mpr
    constructor
    · intro y _
      obtain ⟨x, hx, rfl⟩ := hs y
      exact ⟨x, hx, 0, by rw [map_zero, sub_self]⟩
    · intro x hx b hb
      obtain ⟨a, ha⟩ := h₀.surjective b
      refine ⟨a, sub_eq_zero.mp (hi _ ?_ ?_)⟩
      · erw [map_sub, d_comp_d_apply, hx, sub_zero]
      · erw [map_sub, ← Hom.comm_apply, ha, hb, sub_self]
  apply (quasiIsoAt_iff_exactAt f n (hk n h h')).mpr
  rw [exactAt_iff_range_eq_ker L (prev ℤ n) (next ℤ n)]
  have := hl n h h'
  exact Subsingleton.elim _ _

/-- Assemble a comparison to a complex supported in degrees zero and one. -/
def homToTwoTerm (f₀ : K.X 0 ⟶ L.X 0) (f₁ : K.X 1 ⟶ L.X 1)
    (hm : K.d (-1) 0 = 0) (hp : L.d 1 2 = 0)
    (hc : f₀ ≫ L.d 0 1 = K.d 0 1 ≫ f₁) : K ⟶ L where
  f n := if h : n = 0 then (K.XIsoOfEq h).hom ≫ f₀ ≫ (L.XIsoOfEq h).inv
    else if h : n = 1 then (K.XIsoOfEq h).hom ≫ f₁ ≫ (L.XIsoOfEq h).inv else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases h : i = 0
    · subst i
      have : j = 1 := by omega
      subst j
      simpa using hc
    by_cases h' : i = 1
    · subst i
      have : j = 2 := by omega
      subst j
      simp [hp]
    by_cases h₀ : j = 0
    · subst j
      have : i = -1 := by omega
      subst i
      simp [hm]
    have h₁ : j ≠ 1 := by omega
    simp [h, h', h₀, h₁]

variable (f₀ : K.X 0 ⟶ L.X 0) (f₁ : K.X 1 ⟶ L.X 1)
  (hm : K.d (-1) 0 = 0) (hp : L.d 1 2 = 0) (hc : f₀ ≫ L.d 0 1 = K.d 0 1 ≫ f₁)

@[simp]
theorem homToTwoTerm_zero : (homToTwoTerm f₀ f₁ hm hp hc).f 0 = f₀ := by
  simp [homToTwoTerm]

@[simp]
theorem homToTwoTerm_one : (homToTwoTerm f₀ f₁ hm hp hc).f 1 = f₁ := by
  simp [homToTwoTerm]

end CochainComplex
