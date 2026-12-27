/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LaurentWeight
public import TauCeti.NumberTheory.Padics.WeightCharacter

/-!
# Characters on the Laurent exponent group of the root tower

Compatible primitive roots give continuous characters for all Laurent exponents
with prime-power denominators. They are independent of the chosen expression for
the exponent, multiply under addition, and are trivial precisely on the integral lattice.
-/

public section

namespace PadicInt

open Multiplicative

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  {R : Type*} [CommRing R] [TopologicalSpace R] {ζ : ℕ → R}
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)

local notation "L[" m "]" => Localization.Away (m : ℤ)

namespace LaurentWeightPresentation

variable {x y : ι → L[p]}

/-- Evaluate the finite character at a chosen level of the root tower. -/
noncomputable def character (a : LaurentWeightPresentation p x) :
    Multiplicative (ι → ℤ_[p]) →ₜ* R :=
  weightCharacter (hζ a.level).pow_eq_one a.residue

include hc

omit [Fact p.Prime] [TopologicalSpace R] in
private theorem root_change {m n : ℕ} (h : m ≤ n) : ζ n ^ (p ^ (n - m)) = ζ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.succ_sub hn, pow_succ', pow_mul, hc, ih]

/-- Raising the denominator leaves the character unchanged. -/
theorem character_raise (a : LaurentWeightPresentation p x) {n : ℕ} (h : a.level ≤ n) :
    (a.raise h).character hζ = a.character hζ := by
  let w : ι → ZMod (p ^ n) := fun i ↦ a.num i
  have hr : (a.raise h).residue = (p ^ (n - a.level) : ℕ) • w := by
    funext i
    change (((p : ℤ) ^ (n - a.level) * a.num i : ℤ) : ZMod (p ^ n)) = _
    simp [w, nsmul_eq_mul]
  have hv : (fun i ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ a.level)) (w i)) =
      a.residue := by
    funext i
    exact ZMod.cast_intCast (pow_dvd_pow p h) _
  change weightCharacter (hζ n).pow_eq_one (a.raise h).residue = _
  rw [hr, weightCharacter_change_level h, hv]
  unfold character
  congr 1
  exact root_change hc h

/-- The character depends only on the fractional exponent vector. -/
theorem character_eq (a b : LaurentWeightPresentation p x) :
    a.character hζ = b.character hζ := by
  let n := max a.level b.level
  have ha : a.level ≤ n := le_max_left _ _
  have hb : b.level ≤ n := le_max_right _ _
  rw [← a.character_raise hζ hc ha, ← b.character_raise hζ hc hb,
    eq_of_level_eq (a.raise ha) (b.raise hb) rfl]

omit hc in
/-- Character multiplication for two numerators at a common level. -/
theorem character_add (a : LaurentWeightPresentation p x) (b : LaurentWeightPresentation p y)
    (h : a.level = b.level) (g : Multiplicative (ι → ℤ_[p])) :
    (a.add b h).character hζ g = a.character hζ g * b.character hζ g := by
  rcases a with ⟨m, u, ha⟩
  rcases b with ⟨n, v, hb⟩
  change m = n at h
  subst n
  have he : (fun i ↦ ((u i + v i : ℤ) : ZMod (p ^ m))) =
      (fun i ↦ (u i : ZMod (p ^ m))) + (fun i ↦ (v i : ZMod (p ^ m))) := by
    funext i
    exact Int.cast_add _ _
  change weightCharacter (hζ m).pow_eq_one (fun i ↦ ((u i + v i : ℤ) : ZMod (p ^ m))) g = _
  rw [he, weightCharacter_add]
  rfl

omit hc in
/-- A character is trivial exactly for integral exponents. -/
theorem character_trivial_iff (a : LaurentWeightPresentation p x) :
    (∀ g, a.character hζ g = 1) ↔ ∃ z : ι → ℤ, ∀ i, algebraMap ℤ L[p] (z i) = x i := by
  classical
  rw [← a.residue_eq_zero_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨i, hi⟩ := exists_weightCharacter_single_ne_one (hζ a.level) hn
    exact hi (h (ofAdd (Pi.single i 1)))
  · intro h g
    simp [character, h, weightCharacter_apply]

end LaurentWeightPresentation

/-- The continuous character of a Laurent monomial with fractional exponents. -/
noncomputable def laurentWeightCharacter (x : ι → L[p]) :
    Multiplicative (ι → ℤ_[p]) →ₜ* R :=
  (LaurentWeightPresentation.choose x).character hζ

include hc in
/-- Compute a Laurent character using any common denominator for the exponent vector. -/
theorem laurentWeightCharacter_eq {x : ι → L[p]} (a : LaurentWeightPresentation p x) :
    laurentWeightCharacter hζ x = weightCharacter (hζ a.level).pow_eq_one a.residue :=
  LaurentWeightPresentation.character_eq hζ hc (LaurentWeightPresentation.choose x) a

theorem laurentWeightCharacter_trivial_iff (x : ι → L[p]) :
    (∀ g, laurentWeightCharacter hζ x g = 1) ↔
      ∃ z : ι → ℤ, ∀ i, algebraMap ℤ L[p] (z i) = x i :=
  (LaurentWeightPresentation.choose x).character_trivial_iff hζ

include hc in
/-- The eigenvalue of a product is the product of the eigenvalues, even if the
monomials were expressed at different levels of the tower. -/
theorem laurentWeightCharacter_add (x y : ι → L[p]) (g : Multiplicative (ι → ℤ_[p])) :
    laurentWeightCharacter hζ (x + y) g =
      laurentWeightCharacter hζ x g * laurentWeightCharacter hζ y g := by
  let a := LaurentWeightPresentation.choose x
  let b := LaurentWeightPresentation.choose y
  let c := a.raise (le_max_left a.level b.level)
  let d := b.raise (le_max_right a.level b.level)
  unfold laurentWeightCharacter
  rw [LaurentWeightPresentation.character_eq hζ hc _ (c.add d rfl),
    LaurentWeightPresentation.character_eq hζ hc (LaurentWeightPresentation.choose x) c,
    LaurentWeightPresentation.character_eq hζ hc (LaurentWeightPresentation.choose y) d]
  exact c.character_add hζ d rfl g

/-- Integral monomials are fixed. -/
theorem laurentWeightCharacter_integral (z : ι → ℤ) (g : Multiplicative (ι → ℤ_[p])) :
    laurentWeightCharacter hζ (fun i ↦ algebraMap ℤ L[p] (z i)) g = 1 :=
  (laurentWeightCharacter_trivial_iff hζ _).mpr ⟨z, fun _ ↦ rfl⟩ g

@[simp]
theorem laurentWeightCharacter_zero (g : Multiplicative (ι → ℤ_[p])) :
    laurentWeightCharacter hζ (0 : ι → L[p]) g = 1 :=
  (laurentWeightCharacter_trivial_iff hζ _).mpr ⟨0, fun _ ↦ map_zero _⟩ g

include hc in
/-- The coordinate action formula for a signed numerator and any valid denominator. -/
theorem laurentWeightCharacter_single [DecidableEq ι] (x : ι → L[p]) (n : ℕ)
    (z : ι → ℤ) (hz : ∀ i, algebraMap ℤ L[p] (z i) =
      algebraMap ℤ L[p] ((p : ℤ) ^ n) * x i) (i : ι) :
    laurentWeightCharacter hζ x (ofAdd (Pi.single i 1)) =
      ζ n ^ (z i : ZMod (p ^ n)).val := by
  let a : LaurentWeightPresentation p x := ⟨n, z, hz⟩
  unfold laurentWeightCharacter
  rw [LaurentWeightPresentation.character_eq hζ hc _ a]
  exact weightCharacter_single (hζ n).pow_eq_one a.residue i

end PadicInt
