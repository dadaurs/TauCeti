/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
# Primitives for adically decaying families of boundaries

If the power torsion in cohomology is bounded uniformly, a boundary divisible by a high
power admits a primitive with a fixed loss of divisibility. Choosing a primitive at maximal
divisibility gives a single choice working simultaneously at every precision.
-/

public section

open CategoryTheory Filter

namespace HomologicalComplex

variable {R : Type*} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Choose a preimage with simultaneous control of all powers of divisibility. -/
lemma exists_controlled_preimage (p : R) (e : ℕ) (f : M →ₗ[R] N) (x : N)
    (hx : ∃ b, f b = x) (hsep : (∀ n : ℕ, ∃ y, p ^ n • y = x) → x = 0)
    (hlift : ∀ (n : ℕ) (y : N), p ^ (n + e) • y = x → ∃ b, f b = p ^ e • y) :
    ∃ b, f b = x ∧ ∀ n : ℕ, (∃ y, p ^ (n + e) • y = x) → ∃ a, p ^ n • a = b := by
  classical
  by_cases hz : x = 0
  · exact ⟨0, by simp [hz], fun n _ ↦ ⟨0, smul_zero _⟩⟩
  have hd (n k : ℕ) (h : n ≤ k) (z : N) :
      ∃ y : N, p ^ n • y = p ^ k • z :=
    ⟨p ^ (k - n) • z, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h]⟩
  have h : ∃ n : ℕ, ¬ ∃ y, p ^ (n + e) • y = x := by
    by_contra! hall
    apply hz
    apply hsep
    intro n
    obtain ⟨z, hz'⟩ := hall n
    exact hz' ▸ hd n (n + e) (by omega) z
  have hb (n : ℕ) (hn : ∃ y, p ^ (n + e) • y = x) : n < Nat.find h := by
    apply lt_of_not_ge
    intro hle
    obtain ⟨z, hz'⟩ := hn
    apply Nat.find_spec h
    obtain ⟨a, ha⟩ := hd (Nat.find h + e) (n + e) (Nat.add_le_add_right hle e) z
    exact ⟨a, ha.trans hz'⟩
  by_cases h0 : Nat.find h = 0
  · obtain ⟨b, rfl⟩ := hx
    exact ⟨b, rfl, fun n hn ↦ False.elim (by have := hb n hn; omega)⟩
  let k := Nat.find h - 1
  obtain ⟨y, hy⟩ := not_not.mp (Nat.find_min h (show k < Nat.find h by unfold k; omega))
  obtain ⟨b, hby⟩ := hlift k y hy
  refine ⟨p ^ k • b, by rw [map_smul, hby, ← mul_smul, ← pow_add, hy], fun n hn ↦ ?_⟩
  have hnk : n ≤ k := Nat.le_sub_one_of_lt (hb n hn)
  exact ⟨p ^ (k - n) • b, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hnk]⟩

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat R) c)

/-- Uniform bounds on power torsion control the divisibility loss in lifting boundaries. -/
lemma exists_controlled_primitive (p : R) (e : ℕ) (i : ι)
    (hreg : ∀ z : K.X (c.next i), p • z = 0 → z = 0)
    (hsep : ∀ z : K.X i, (∀ n : ℕ, ∃ y, p ^ n • y = z) → z = 0)
    (htor : ∀ z : K.homology i, ∀ n : ℕ, p ^ n • z = 0 → p ^ e • z = 0)
    (x : K.X i) (hx : ∃ b, K.d (c.prev i) i b = x) :
    ∃ b, K.d (c.prev i) i b = x ∧
      ∀ n : ℕ, (∃ y, p ^ (n + e) • y = x) → ∃ a, p ^ n • a = b := by
  refine exists_controlled_preimage p e (K.d (c.prev i) i).hom x hx (hsep x) ?_
  intro n y hy
  have hzero (k : ℕ) (z : K.X (c.next i)) (hz : p ^ k • z = 0) : z = 0 := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [pow_succ', mul_smul] at hz
      exact ih (hreg _ hz)
  have hcy : K.d i (c.next i) y = 0 := by
    apply hzero (n + e)
    obtain ⟨b, hb⟩ := hx
    rw [← map_smul, hy, ← hb, ← ModuleCat.comp_apply, d_comp_d]
    rfl
  let z := K.moduleCatCyclesMk y (c.next i) rfl hcy
  have hz : K.iCycles i z = y := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hclass (k : ℕ) : p ^ k • K.homologyπ i z = 0 ↔
      ∃ b, K.d (c.prev i) i b = p ^ k • y := by
    rw [← map_smul, K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl, map_smul, hz]
  exact (hclass e).mp (htor _ (n + e) ((hclass _).mpr (hy.symm ▸ hx)))

variable {J : Type*} (L : J → HomologicalComplex (ModuleCat R) c) (π : ∀ j, K ⟶ L j)

/-- Cohomology of a degreewise completed sum injects into the product if the power torsion
of the coordinate cohomology groups is uniformly bounded. Only the degree of interest and
its two neighbours enter the hypotheses. -/
lemma homologyMap_jointly_injective_of_decay (p : R) (e : ℕ) (i : ι)
    (hinj : ∀ x y : K.X i, (∀ j, (π j).f i x = (π j).f i y) → x = y)
    (hdec : ∀ x : K.X i, ∀ n : ℕ, ∀ᶠ j in cofinite, ∃ y, p ^ n • y = (π j).f i x)
    (hlift : ∀ b : ∀ j, (L j).X (c.prev i),
      (∀ n : ℕ, ∀ᶠ j in cofinite, ∃ a, p ^ n • a = b j) →
      ∃ y, ∀ j, (π j).f (c.prev i) y = b j)
    (hreg : ∀ j, ∀ z : (L j).X (c.next i), p • z = 0 → z = 0)
    (hsep : ∀ j, ∀ z : (L j).X i, (∀ n : ℕ, ∃ y, p ^ n • y = z) → z = 0)
    (htor : ∀ j, ∀ z : (L j).homology i, ∀ n : ℕ, p ^ n • z = 0 → p ^ e • z = 0) :
    Function.Injective (fun x : K.homology i ↦ fun j ↦ homologyMap (π j) i x) := by
  suffices h : ∀ x : K.homology i, (∀ j, homologyMap (π j) i x = 0) → x = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (h (x - y) fun j ↦ by rw [map_sub, sub_eq_zero]; exact congrFun hxy j)
  intro x
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective i x
  intro hz
  have hx (j : J) : ∃ b, (L j).d (c.prev i) i b = (π j).f i (K.iCycles i z) := by
    have hj := hz j
    rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
      (L j).moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl,
      moduleCat_iCycles_cyclesMap_apply] at hj
    exact hj
  choose b hb hprec using fun j ↦
    (L j).exists_controlled_primitive p e i (hreg j) (hsep j) (htor j) _ (hx j)
  obtain ⟨y, hy⟩ := hlift b fun n ↦
    (hdec (K.iCycles i z) (n + e)).mono fun j hj ↦ hprec j n hj
  refine (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl z).mpr ⟨y, hinj _ _ ?_⟩
  intro j
  rw [← Hom.comm_apply, hy, hb]

end HomologicalComplex
